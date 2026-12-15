module

public import ShuffleSquare.Automata.Scaling

@[expose] public section

/-!
# A linear bit bound for the scaled row masses

For each cut and phase we bound the total mass of the current generations.
A complete transfer through m positions contributes a factor of at most
(2B)^m to scaled mass. Summing over earlier cuts gives (4B)^t.
-/

namespace ShuffleSquare.Automata
open Generations Finset
noncomputable section

def mass (A : Lang) := A (fun _ => 1)

variable {A : Lang}

theorem Positive.mono (h : Positive A) (f g : Value) (hfg : ∀ x, f x ≤ g x) :
    A f ≤ A g := by
  have he := h (g-f) (fun x => sub_nonneg.mpr (hfg x))
  rwa [map_sub, sub_nonneg] at he

theorem Positive.mass_nonneg (h : Positive A) : 0 ≤ mass A := h _ (fun _ => zero_le_one)

theorem mass_step (h : Positive A) (a : Letter) : mass (step a A) ≤ mass A := by
  apply h.mono (read a fun _ => 1)
  intro x
  cases x with
  | nil => exact zero_le_one
  | cons b t => rw [read]; split <;> norm_num

theorem mass_promote (c : Phase) (h : Positive A) : mass (promote c A) ≤ mass A := by
  rw [promote]
  split
  · apply h.mono (fun q => reset q (fun _ => 1))
    intro q
    have hc : (bucket q).card ≤ 5 ^ q.length := by
      simpa [Letter, Fintype.card_fun] using card_le_univ (bucket q)
    rw [reset, div_le_iff₀ (by positivity), one_mul, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hc
  · exact le_rfl

theorem mass_finish (h : Positive A) (u : Word) :
    mass (finish u A) ≤ 2^u.length * mass A := by
  induction u generalizing A with
  | nil =>
    rw [List.length_nil, pow_zero, one_mul]
    exact h.mass_nonneg
  | cons a u ih =>
    cases u with
    | nil =>
      rw [finish_one, mass, LinearMap.smul_apply, smul_eq_mul, single_apply, mul_one]
      have hb : A (test [a]) ≤ mass A := by
        apply h.mono
        intro x
        unfold test
        split <;> norm_num
      exact hb.trans (le_mul_of_one_le_left h.mass_nonneg (by norm_num))
    | cons b t =>
      have hb := (ih (h.step a)).trans
        (mul_le_mul_of_nonneg_left (mass_step h a) (by positivity))
      rw [finish_cons, List.length_cons, pow_succ', mul_assoc, two_mul]
      exact add_le_add (ih h) hb

theorem D_pos : 0 < D := by norm_num [D]
theorem B_pos : 0 < B := by norm_num [B]

theorem mass_transfer (w : Word) (j t : ℕ) (hj : j ≤ t) (h : Positive A) :
    D^t * mass (transfer w j t A) ≤ (2*B)^(t-j) * (D^j * mass A) := by
  have hlen : (block w j t).length ≤ t-j := by simp [block]
  have hb := (mass_finish h (block w j t)).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hlen) h.mass_nonneg)
  change D^t * (beta^(t-j) * mass (finish (block w j t) A)) ≤ _
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb
    (pow_nonneg beta_pos.le _)) (pow_nonneg D_pos.le _)) ?_
  have he : D^t = D^(t-j) * D^j := by rw [← pow_add, Nat.sub_add_cancel hj]
  rw [he, ← D_beta, mul_pow, mul_pow]
  exact le_of_eq (by ring)

private theorem dyadic_sum (n : ℕ) : (1 : ℚ) + ∑ j ∈ range n, (2 : ℚ)^j = 2^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ← add_assoc, ih, pow_succ', two_mul]

theorem scaled_mass (w : Word) (t : ℕ) (c : Phase) :
    D^t * mass (row w t c) ≤ (4*B)^t := by
  induction t using Nat.strong_induction_on generalizing c with
  | ind t ih =>
    have hf : mass (fresh w t) ≤ 1 := by
      cases t with
      | zero => exact zero_le_one
      | succ => exact le_rfl
    have ho : Positive (incoming w t c) := by
      refine (fits_incoming w c (le_refl t) (m := base t ^ ((turn.symm c).val+1)) ?_).positive
      exact fun j hj => row_size w _ hj.le
    have hp := mass_promote c ho
    have he : (4*B)^t = (2*B)^t * (1 + ∑ j ∈ range t, (2 : ℚ)^j) := by
      rw [dyadic_sum, ← mul_pow, show 2*B*2 = 4*B by ring]
    rw [row_eq, he, mul_add, mul_one, mul_sum]
    change D^t * (mass (fresh w t) + mass (promote c (incoming w t c))) ≤ _
    rw [mul_add]
    refine add_le_add ?_ ((mul_le_mul_of_nonneg_left hp (pow_nonneg D_pos.le _)).trans ?_)
    · have hD : D ≤ 2*B := by norm_num [D, B]
      exact (mul_le_of_le_one_right (pow_nonneg D_pos.le _) hf).trans
        (pow_le_pow_left₀ D_pos.le hD _)
    rw [incoming, mass, LinearMap.sum_apply, mul_sum]
    refine sum_le_sum fun j hj => ?_
    have hlt := mem_range.mp hj
    have ha := (row_size w (turn.symm c) (le_refl j)).positive
    have hk := mul_le_mul_of_nonneg_left (ih j hlt (turn.symm c))
      (pow_nonneg (show (0 : ℚ) ≤ 2 * B from by norm_num [B]) (t-j))
    refine (mass_transfer w j t hlt.le ha).trans (hk.trans ?_)
    have hm : (2*B)^t = (2*B)^(t-j) * (2*B)^j := by
      rw [← pow_add, Nat.sub_add_cancel hlt.le]
    rw [hm, mul_assoc, ← mul_pow, show 2*B*2 = 4*B by ring]

end
end ShuffleSquare.Automata
