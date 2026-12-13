module

public import ShuffleSquare.Soundness
public import Mathlib.Algebra.Group.Fin.Basic

@[expose] public section

/-!
# Periodic replacement of queues

A phase advances by one after each generation. At wraparound a queue
is replaced by all queues of the same length, view and scale. The
replacement stays within budget and includes the original queue.
-/

namespace ShuffleSquare.Generations

open Finset

abbrev K : ℕ := 1500
abbrev Phase := Fin K

def turn : Equiv.Perm Phase := Equiv.addRight 1

def beta : ℚ := 3537 / 3535

theorem beta_pos : 0 < beta := by norm_num [beta]

theorem rate_eq : beta * rho = rate := by norm_num [beta, rho, rate]

def gain : ℚ := beta ^ K

theorem gain_pos : 0 < gain := pow_pos beta_pos _

theorem one_le_gain : 1 ≤ gain := one_le_pow₀ (by norm_num [beta] : 1 ≤ beta)

/-- This pays for one forgotten letter per push-pop pair. -/
theorem five_le_gain_sq : 5 ≤ gain ^ 2 := by
  have h : 5 * 3535 ^ 3000 ≤ (3537 : ℕ) ^ 3000 := by decide +kernel
  rw [gain, ← pow_mul, beta, div_pow, le_div_iff₀ (by positivity)]
  change 5 * (3535 : ℚ) ^ 3000 ≤ 3537 ^ 3000
  exact_mod_cast h

open scoped Classical in
noncomputable def bucket (q : Word) : Finset (Fin q.length → Letter) :=
  univ.filter fun r => view (List.ofFn r) = view q ∧ phi (List.ofFn r) = phi q

noncomputable def reset (q : Word) (f : Word → ℚ) : ℚ :=
  (∑ r ∈ bucket q, f (List.ofFn r)) / 5 ^ q.length

theorem reset_nonneg {q : Word} {f : Word → ℚ} (h : ∀ r, 0 ≤ f r) : 0 ≤ reset q f :=
  div_nonneg (sum_nonneg fun i _ => h (List.ofFn i)) (by positivity)

/-- The unmodified queue survives with weight at least 5^(-length). -/
theorem reset_keeps (q : Word) {f : Word → ℚ} (h : ∀ r, 0 ≤ f r) :
    f q / 5 ^ q.length ≤ reset q f := by
  have hm : q.get ∈ bucket q := by simp [bucket]
  have he := single_le_sum (f := fun i => f (List.ofFn i)) (fun i _ => h _) hm
  rw [List.ofFn_get] at he
  exact div_le_div_of_nonneg_right he (by positivity)

theorem reset_fee {S : Type} {T : Table S} (h : T.Valid) (w q : Word) :
    reset q (h.potential.fee w) ≤ h.potential.fee w q := by
  classical
  have he (r) (hr : r ∈ bucket q) :
      h.potential.fee w (List.ofFn r) = h.potential.fee w q := by
    obtain ⟨hd, hp⟩ := (mem_filter.mp hr).2
    change T.fee w (List.ofFn r) = T.fee w q
    simp only [Table.fee, Table.value, phi_map _ (h.names w).injective, view_map, hd, hp]
  have hc : (bucket q).card ≤ 5 ^ q.length := by
    simpa [Letter, Fintype.card_fun] using card_le_univ (bucket q)
  rw [reset, div_le_iff₀ (by positivity), sum_congr rfl he, sum_const, nsmul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (h.potential.nonneg _ _)

/-- A generation handoff, with an optional replacement on wraparound. -/
noncomputable def handoff (q : Word) (c : Phase) (f : Word → Phase → ℚ) :=
  if turn c = 0 then reset q (fun r => f r (turn c)) else f q (turn c)

theorem handoff_nonneg (q : Word) (c : Phase) {f : Word → Phase → ℚ}
    (h : ∀ r i, 0 ≤ f r i) : 0 ≤ handoff q c f := by
  unfold handoff
  split
  · exact reset_nonneg fun r => h _ _
  · exact h _ _

theorem handoff_fee {S : Type} {T : Table S} (h : T.Valid) (w q : Word) (c : Phase) :
    handoff q c (fun r _ => h.potential.fee w r) ≤ h.potential.fee w q := by
  unfold handoff
  split
  · exact reset_fee h w q
  · exact le_rfl

theorem handoff_sum (q : Word) (c : Phase) (f : Letter → Word → Phase → ℚ)
    (g : Word → Phase → ℚ) (h : ∀ r i, (∑ a, f a r i) ≤ rate * g r i) :
    (∑ a, handoff q c (f a)) ≤ rate * handoff q c g := by
  by_cases hc : turn c = 0
  · simp only [handoff, ite_eq_left hc, reset, div_eq_mul_inv, ← sum_mul]
    rw [sum_comm, ← mul_assoc, mul_sum]
    exact mul_le_mul_of_nonneg_right (sum_le_sum fun r _ => h _ _) (by positivity)
  · simp only [handoff, ite_eq_right hc]
    exact h _ _

end ShuffleSquare.Generations
