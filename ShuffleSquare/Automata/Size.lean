module

public import ShuffleSquare.Automata.Rows
public import ShuffleSquare.Automata.Layers
public import ShuffleSquare.Automata.ResetGraph

@[expose] public section

/-!
# Polynomial size for all rows

We allow two vertices for the new one-letter language. A phase-zero
replacement bounds the remaining vertices by a quadratic in n. Between
replacements we multiply by at most n for the choice of cut and n again
for the length of the block.
-/

namespace ShuffleSquare.Automata
open Generations Finset
noncomputable section

variable {t n m : ℕ} (w : Word) (c : Phase)

theorem fits_fresh (h : t ≤ n) : Fits n 2 (fresh w t) := by
  cases t with
  | zero => exact fits_zero
  | succ i => exact (fits_letter _).enlarge (by omega) le_rfl

theorem block_le (j : ℕ) (h : t ≤ n) : (block w j t).length ≤ n := by
  rw [block, List.length_take]
  omega

theorem short_incoming (h : t ≤ n) : Short n (incoming w t c) := by
  refine Short.sum _ _ ?_
  intro j _
  exact ((short_finish _ _).mono (block_le w j h)).scale _

theorem fits_incoming (h : t ≤ n)
    (hp : ∀ j < t, Fits n m (row w j (turn.symm c))) :
    Fits n (n * (n*m)) (incoming w t c) := by
  have hb (j) (hj : j < t) :
      Fits n (n*m) (transfer w j t (row w j (turn.symm c))) := by
    have hl := block_le w j h
    exact (((hp _ hj).finish _).enlarge hl (Nat.mul_le_mul_right _ hl)).scale
      (pow_nonneg beta_pos.le _)
  exact (fits_sum _ t hb).enlarge le_rfl (Nat.mul_le_mul_right _ h)

def base (n : ℕ) := (alphabetFactor + 3) * (n+1)^2

private theorem initial_size (n : ℕ) :
    2 + alphabetFactor * (n+1)^2 ≤ base n := by
  rw [base, add_mul]
  have h : 1 ≤ (n+1)^2 := by exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  omega

private theorem next_size (n i : ℕ) :
    2 + n * (n * base n ^ i) ≤ base n ^ (i+1) := by
  have hb : 2 + n*n ≤ base n := by
    have he : 3 * (n+1)^2 = 3*(n*n) + 6*n + 3 := by ring
    rw [base, add_mul, he]
    omega
  have hp : 1 ≤ base n ^ i := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
  rw [pow_succ', ← mul_assoc]
  refine le_trans ?_ (Nat.mul_le_mul_right (base n ^ i) hb)
  rw [add_mul]
  omega

private theorem phase_step (hc : c ≠ 0) : (turn.symm c).val + 1 = c.val := by
  have he := congrArg Fin.val (turn.apply_symm_apply c)
  generalize turn.symm c = i at *
  change (i.val + 1) % K = c.val at he
  have hi := i.isLt
  have hc' : c.val ≠ 0 := by
    intro h
    exact hc (Fin.ext h)
  unfold K at *
  omega

@[simp] theorem row_zero : row w 0 c = 0 := by
  rw [row_eq]
  simp [fresh, incoming]

@[simp] theorem row_one : row w 1 c = fresh w 1 := by
  rw [row_eq]
  simp [incoming, transfer]

/-- The implementation shares a single slot for all phases at or beyond
t-1 because none of these histories has wrapped around. -/
theorem share_phases (d : Phase) (hc : t ≤ c.val+1) (hd : t ≤ d.val+1) :
    row w t c = row w t d := by
  induction t using Nat.strong_induction_on generalizing c d with
  | ind t ih =>
    by_cases ht : t ≤ 1
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl <;> simp
    have hc' : c ≠ 0 := by intro he; rw [he, Fin.val_zero] at hc; omega
    have hd' : d ≠ 0 := by intro he; rw [he, Fin.val_zero] at hd; omega
    rw [row_eq, row_eq w t d, promote, promote, ite_eq_right hc', ite_eq_right hd',
      LinearMap.id_apply, LinearMap.id_apply, incoming, incoming]
    refine congrArg (_ + ·) (sum_congr rfl fun j hj => ?_)
    have hj' := mem_range.mp hj
    rw [ih j hj' (turn.symm c) (turn.symm d) (by rw [phase_step c hc']; omega)
      (by rw [phase_step d hd']; omega)]

/-- At every cut through n, phase c needs at most a fixed constant times
(n+1)^(2c+2) vertices. At most n edges occur along any path. -/
theorem row_size (h : t ≤ n) : Fits n (base n ^ (c.val+1)) (row w t c) := by
  induction t using Nat.strong_induction_on generalizing c with
  | ind t ih =>
    have hi := fits_incoming w c h
      (m := base n ^ ((turn.symm c).val+1)) (fun j hj => ih j hj _ (by omega))
    rw [row_eq, promote]
    by_cases hc : c = 0
    · subst c
      simp only [ite_true, Fin.val_zero, zero_add, pow_one]
      exact ((fits_fresh w h).add (fits_reset (short_incoming w 0 h) hi.positive)).enlarge
        le_rfl (initial_size _)
    · rw [ite_eq_right hc, LinearMap.id_apply]
      rw [phase_step c hc] at hi
      exact ((fits_fresh w h).add hi).enlarge le_rfl (next_size n c.val)

/-- Uniform polynomial bound over the entire fixed set of phases. -/
theorem row_bound (h : t ≤ n) :
    Fits n ((alphabetFactor+3)^K * (n+1)^3000) (row w t c) := by
  have h1 : 1 ≤ base n := by unfold base; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  refine (row_size w c h).enlarge le_rfl ?_
  apply le_trans (pow_le_pow_right₀ h1 (show c.val + 1 ≤ K from c.isLt))
  rw [base, mul_pow, ← pow_mul, show 2*K = 3000 by decide]

end
end ShuffleSquare.Automata
