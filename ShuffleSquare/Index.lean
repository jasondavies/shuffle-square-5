module

public import ShuffleSquare.Automata.Evaluation
public import ShuffleSquare.Generations.Safety
public import Mathlib.Data.Rat.Floor

@[expose] public section

/-!
# Indexing a large family of free words

The capacity is the remaining growth factor times the positive score,
normalized by the initial budget and rounded up. The five child capacities
cover the parent interval, and a leaf has room for at most one index.
-/

namespace ShuffleSquare.Index
open Automata Generations Finset

/-- Sum of the first j intervals, in alphabet order. -/
def before (C : Letter → ℕ) (j : ℕ) :=
  ∑ a : Letter, if a.val < j then C a else 0

def FitsAt (C : Letter → ℕ) (i : ℕ) (a : Letter) :=
  before C a.val ≤ i ∧ i < before C a.val + C a

instance (C : Letter → ℕ) (i : ℕ) (a : Letter) : Decidable (FitsAt C i a) := by
  unfold FitsAt
  infer_instance

theorem before_succ (C : Letter → ℕ) (a : Letter) :
    before C (a.val+1) = before C a.val + C a := by
  have he (b : Letter) : (if b.val < a.val+1 then C b else 0) =
      (if b.val < a.val then C b else 0) + (if a = b then C b else 0) := by
    by_cases h : a = b
    · subst b; simp
    · have ne : a.val ≠ b.val := fun e => h (Fin.ext e)
      simp only [ite_eq_right h, add_zero, show b.val < a.val+1 ↔ b.val < a.val by omega]
  simp only [before, he, sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte]

theorem covered (C : Letter → ℕ) (i : ℕ) (hi : i < ∑ a, C a) :
    ∃ a, FitsAt C i a := by
  by_contra h
  have hb (j : ℕ) (hj : j ≤ 5) : before C j ≤ i := by
    induction j with
    | zero => simp [before]
    | succ j ih =>
      let a : Letter := ⟨j, hj⟩
      change before C (a.val+1) ≤ i
      rw [before_succ]
      exact le_of_not_gt fun e => h ⟨a, ih (by omega), e⟩
  have ht := hb 5 le_rfl
  simp [before] at ht
  exact hi.not_ge ht

def pick (C : Letter → ℕ) (i : ℕ) : Letter :=
  ((List.finRange 5).find? fun a => decide (FitsAt C i a)).getD 0

theorem picked (C : Letter → ℕ) (i : ℕ) (hi : i < ∑ a, C a) :
    FitsAt C i (pick C i) := by
  unfold pick
  cases he : (List.finRange 5).find? (fun a => decide (FitsAt C i a)) with
  | some a =>
    have ha := List.find?_some he
    exact of_decide_eq_true ha
  | none =>
    obtain ⟨a, ha⟩ := covered C i hi
    have hh := List.find?_eq_none.mp he a (List.mem_finRange a)
    simp [ha] at hh

noncomputable section
variable (P : Potential)

def capacity (w : Word) (k : ℕ) : ℕ :=
  ⌈rate^k * evalScore P w / P.budget []⌉₊

def children (w : Word) (k : ℕ) (a : Letter) := capacity P (w ++ [a]) k

theorem root (n : ℕ) : capacity P [] n = ⌈rate^n⌉₊ := by
  rw [capacity, evalScore_eq, Generations.score, cost, sub_zero,
    mul_div_cancel_right₀ _ P.start.ne']

theorem leaf (w : Word) : capacity P w 0 ≤ 1 := by
  rw [capacity, Nat.ceil_le, pow_zero, one_mul, Nat.cast_one, div_le_iff₀ P.start, one_mul,
    evalScore_eq, Generations.score]
  exact (sub_le_self _ (cost_nonneg P w w)).trans (P.bound w)

theorem capacity_pos (w : Word) (n : ℕ) :
    0 < capacity P w n ↔ 0 < Generations.score P w := by
  rw [capacity, Nat.ceil_pos, evalScore_eq, lt_div_iff₀ P.start, zero_mul,
    mul_pos_iff_of_pos_left (pow_pos rate_pos _)]

theorem enough (h : Stable P) (w : Word) (k : ℕ) :
    capacity P w (k+1) ≤ ∑ a, children P w k a := by
  rw [capacity, Nat.ceil_le, Nat.cast_sum]
  refine le_trans ?_ (sum_le_sum fun a _ => Nat.le_ceil
    (rate^k * evalScore P (w ++ [a]) / P.budget []))
  simp only [evalScore_eq, div_eq_mul_inv, ← sum_mul, ← mul_sum]
  rw [pow_succ, mul_assoc (rate^k)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (growth h w)
    (pow_pos rate_pos _).le) (inv_nonneg.mpr P.start.le)

/-- Encode the index by successively choosing an interval and subtracting
its starting offset. Only in-range indices are used. -/
def encode (w : Word) : ℕ → ℕ → Word
  | 0, _ => []
  | k+1, i =>
    let C := children P w k
    let a := pick C i
    a :: encode (w ++ [a]) k (i - before C a.val)

/-- Inverse on the image of the encoder. -/
def readIndex (w : Word) : Word → ℕ
  | [] => 0
  | a::u => before (children P w u.length) a.val + readIndex (w ++ [a]) u

private theorem free_step (w : Word) (hw : Free w) (a : Letter)
    (hn : [] ∉ pending (w ++ [a])) : Free (w ++ [a]) := by
  rintro u ⟨p, t, he⟩ hu
  cases t using List.reverseRecOn with
  | nil =>
    rw [List.append_nil] at he
    rw [← he] at hn
    exact hn (hu.closed p)
  | append_singleton t b =>
    rw [← List.append_assoc] at he
    exact hw u ⟨p, t, List.append_inj_left' he (by simp)⟩ hu

theorem encode_spec (h : Stable P) (w : Word) (k i : ℕ)
    (hw : Free w) (hi : i < capacity P w k) :
    (encode P w k i).length = k ∧ Free (w ++ encode P w k i) ∧
    readIndex P w (encode P w k i) = i := by
  induction k generalizing w i with
  | zero =>
    have h0 : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (hi.trans_le (leaf P w)))
    simp [encode, readIndex, hw, h0]
  | succ k ih =>
    let C := children P w k
    let a := pick C i
    let j := i - before C a.val
    have hit : FitsAt C i a := picked _ _ (hi.trans_le (enough P h w k))
    obtain ⟨hlo, hhi⟩ := hit
    have hj : j < C a := by unfold j; omega
    have hp := (capacity_pos P (w ++ [a]) k).mp (Nat.zero_lt_of_lt hj)
    have hf := free_step w hw a (no_return P _ hp)
    obtain ⟨hl, hg, hr⟩ := ih (w ++ [a]) j hf hj
    change (a :: encode P (w ++ [a]) k j).length = k+1 ∧
      Free (w ++ (a :: encode P (w ++ [a]) k j)) ∧
      readIndex P w (a :: encode P (w ++ [a]) k j) = i
    refine ⟨by rw [List.length_cons, hl], by simpa using hg, ?_⟩
    rw [readIndex, hl, hr]
    exact Nat.add_sub_of_le hlo

theorem from_empty (h : Stable P) (n i : ℕ) (hi : i < ⌈rate^n⌉₊) :
    (encode P [] n i).length = n ∧ Free (encode P [] n i) ∧
    readIndex P [] (encode P [] n i) = i := by
  have he : Free [] := by
    rintro x ⟨p, t, hpt⟩ hx
    simp only [List.append_eq_nil_iff] at hpt
    exact hx.1 hpt.1.2
  simpa using encode_spec P h [] n i he ((root P n).symm ▸ hi)

end
end ShuffleSquare.Index
