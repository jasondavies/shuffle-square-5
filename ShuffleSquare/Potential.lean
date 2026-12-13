module

public import ShuffleSquare.Words
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
## A local criterion for avoidance

The weight of a prefix is its budget minus the charges for all unfinished
shuffles at that prefix. Positive weight excludes a completed shuffle.
The two local inequalities imply growth of the sum of the weights, even
after every nonpositive branch is removed.
-/

namespace ShuffleSquare

def rho : ℚ := 707 / 200

def rate : ℚ := 3537 / 1000

theorem rho_pos : 0 < rho := by norm_num [rho]

theorem rate_pos : 0 < rate := by norm_num [rate]

theorem rho_le_rate : rho ≤ rate := by norm_num [rho, rate]

/-- The local inequalities refer to individual concrete queues. The
functions can vanish on branches the chosen automaton has discarded. -/
structure Potential where
  budget : Word → ℚ
  fee : Word → Word → ℚ
  start : 0 < budget []
  bound : ∀ w, budget w ≤ budget []
  nonneg : ∀ w q, 0 ≤ fee w q
  terminal : ∀ w, fee w [] = budget w
  outer : ∀ w, rate * budget w ≤
    ∑ a : Letter, (budget (w ++ [a]) - fee (w ++ [a]) [a])
  inner : ∀ w (b : Letter) t,
    (∑ a : Letter, fee (w ++ [a]) ((b :: t) ++ [a])) + fee (w ++ [b]) t ≤
      rho * fee w (b :: t)

namespace Potential

variable (P : Potential)

def charge (w : Word) (qs : List Word) := (qs.map (P.fee w)).sum

@[simp] theorem charge_nil (w : Word) : P.charge w [] = 0 := rfl

@[simp] theorem charge_cons (w q : Word) (qs : List Word) :
    P.charge w (q :: qs) = P.fee w q + P.charge w qs := by
  simp [charge]

theorem charge_nonneg (w : Word) (qs : List Word) : 0 ≤ P.charge w qs := by
  induction qs with
  | nil => exact le_rfl
  | cons q qs ih => rw [charge_cons]; exact add_nonneg (P.nonneg w q) ih

private theorem fee_le_charge (w : Word) {q : Word} {qs : List Word} (h : q ∈ qs) :
    P.fee w q ≤ P.charge w qs := by
  induction qs with
  | nil => simp at h
  | cons r rs ih =>
    rw [charge_cons]
    rcases List.mem_cons.mp h with rfl | hm
    · exact le_add_of_nonneg_right (P.charge_nonneg _ _)
    · exact (ih hm).trans (le_add_of_nonneg_left (P.nonneg _ _))

/-- Sum the single-queue inequality over the current list, with multiplicity. -/
private theorem advance_le (w : Word) (qs : List Word) (h : [] ∉ qs) :
    (∑ a : Letter, P.charge (w ++ [a]) (qs.flatMap (moves a))) ≤
      rho * P.charge w qs := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    rw [List.mem_cons, not_or] at h
    obtain ⟨hq, hs⟩ := h
    cases q with
    | nil => contradiction
    | cons b t =>
      have step (a : Letter) :
          P.charge (w ++ [a]) (((b :: t) :: qs).flatMap (moves a)) =
            P.fee (w ++ [a]) ((b :: t) ++ [a]) +
            (if a = b then P.fee (w ++ [a]) t else 0) +
            P.charge (w ++ [a]) (qs.flatMap (moves a)) := by
        by_cases he : a = b <;> simp [moves, he, add_assoc]
      simp_rw [step]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
          ite_eq_left (Finset.mem_univ _), charge_cons, mul_add]
      exact add_le_add (P.inner w b t) (ih hs)

def score (w : Word) : ℚ := P.budget w - P.charge w (pending w)

@[simp] theorem score_nil : P.score [] = P.budget [] := by simp [score]

theorem no_return {w : Word} (h : 0 < P.score w) : [] ∉ pending w := by
  intro hm
  have hc := P.fee_le_charge w hm
  rw [P.terminal] at hc
  exact (not_lt_of_ge hc) (sub_pos.mp h)

theorem growth {w : Word} (hw : 0 < P.score w) :
    rate * P.score w ≤ ∑ a : Letter, P.score (w ++ [a]) := by
  have step (a : Letter) : P.score (w ++ [a]) =
      (P.budget (w ++ [a]) - P.fee (w ++ [a]) [a]) -
       P.charge (w ++ [a]) ((pending w).flatMap (moves a)) := by
    simp [score, extend, sub_add_eq_sub_sub]
  simp_rw [step]
  rw [Finset.sum_sub_distrib, score, mul_sub]
  exact sub_le_sub (P.outer w) ((P.advance_le w _ (P.no_return hw)).trans
    (mul_le_mul_of_nonneg_right rho_le_rate (P.charge_nonneg _ _)))

/-- Retain a word exactly when its weight has stayed positive. -/
def Live (w : Word) : Prop := ∀ p t : Word, p ++ t = w → 0 < P.score p

@[simp] theorem live_nil : P.Live [] := by
  intro p t eq
  obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp eq
  exact P.score_nil.symm ▸ P.start

theorem live_pos {w : Word} (hw : P.Live w) : 0 < P.score w := hw w [] (by simp)

theorem live_snoc {w : Word} {a : Letter} (hw : P.Live w) (h : 0 < P.score (w ++ [a])) :
    P.Live (w ++ [a]) := by
  intro p t eq
  cases t using List.reverseRecOn with
  | nil => simp only [List.append_nil] at eq; exact eq.symm ▸ h
  | append_singleton r b =>
    rw [← List.append_assoc] at eq
    exact hw p r (List.append_inj_left' eq (by simp))

theorem live_free {w : Word} (hw : P.Live w) : Free w := by
  rintro u ⟨p, t, h⟩ hu
  exact P.no_return (hw (p ++ u) t h) (hu.closed p)

open scoped Classical in
noncomputable def mass (w : Word) : ℚ := if P.Live w then P.score w else 0

theorem mass_nonneg (w : Word) : 0 ≤ P.mass w := by
  unfold mass
  split
  · exact (P.live_pos ‹_›).le
  · exact le_rfl

theorem mass_growth (w : Word) :
    rate * P.mass w ≤ ∑ a : Letter, P.mass (w ++ [a]) := by
  by_cases h : P.Live w
  · rw [mass, ite_eq_left h]
    refine (P.growth (P.live_pos h)).trans (Finset.sum_le_sum fun a _ => ?_)
    by_cases he : 0 < P.score (w ++ [a])
    · exact le_of_eq (by rw [mass, ite_eq_left (P.live_snoc h he)])
    · exact (not_lt.mp he).trans (P.mass_nonneg _)
  · rw [mass, ite_eq_right h, mul_zero]
    exact Finset.sum_nonneg fun _ _ => P.mass_nonneg _

private theorem total_lower (n : ℕ) :
    rate ^ n * P.budget [] ≤ ∑ x : Fin n → Letter, P.mass (List.ofFn x) := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    refine (mul_le_mul_of_nonneg_left ih rate_pos.le).trans ?_
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun x _ => P.mass_growth (List.ofFn x)).trans ?_
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    apply le_of_eq
    refine Fintype.sum_equiv (Fin.snocEquiv fun _ : Fin (n + 1) => Letter) _ _ ?_
    rintro ⟨a, x⟩
    rw [List.ofFn_succ']
    simp [Fin.snocEquiv, List.concat_eq_append]

include P in
theorem lower_bound (n : ℕ) : rate ^ n ≤ (count n : ℚ) := by
  classical
  apply le_of_mul_le_mul_right _ P.start
  refine (P.total_lower n).trans ?_
  unfold count
  rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro x _
  rw [mass]
  split
  · rename_i h
    rw [ite_eq_left (P.live_free h)]
    exact (sub_le_self _ (P.charge_nonneg _ _)).trans (P.bound _)
  · split
    · exact P.start.le
    · exact le_rfl

end Potential
end ShuffleSquare
