module

public import ShuffleSquare.Potential
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! An elementary rational form of AM–GM for the average over phases. -/

namespace ShuffleSquare.Generations
open Finset

/-- If the geometric mean is at least m, so is the arithmetic mean.
To eliminate a low entry x, pair it with a high entry y and replace
the pair by m and x + y - m. This can only increase the product. -/
public theorem lower_mean {ι : Type} (s : Finset ι) (f : ι → ℚ) {m : ℚ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hprod : m ^ s.card ≤ ∏ i ∈ s, f i) :
    s.card * m ≤ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.strongInductionOn generalizing f with
  | _ s ih =>
    by_cases hall : ∀ i ∈ s, m ≤ f i
    · simpa using sum_le_sum hall
    push Not at hall
    obtain ⟨i, hi, hlow⟩ := hall
    let t := s.erase i
    have hsub : t ⊂ s := erase_ssubset hi
    have ht (j) (hj : j ∈ t) : 0 ≤ f j := hf j (hsub.1 hj)
    have hc : t.card + 1 = s.card := card_erase_add_one hi
    have hpos := (hf i hi).trans_lt hlow
    rw [← hc, pow_succ, ← prod_erase_mul s f hi] at hprod
    change m ^ t.card * m ≤ (∏ j ∈ t, f j) * f i at hprod
    by_cases hsmall : ∀ j ∈ t, f j ≤ m
    · have hp : (∏ j ∈ t, f j) ≤ m ^ t.card := by
        simpa using prod_le_prod₀ ht hsmall
      exact (hprod.not_gt ((mul_le_mul_of_nonneg_right hp (hf i hi)).trans_lt
        (mul_lt_mul_of_pos_left hlow (pow_pos hpos _)))).elim
    push Not at hsmall
    obtain ⟨j, hj, hbig⟩ := hsmall
    let g (k : ι) := if k = j then f i + f j - m else f k
    have gj : g j = f i + f j - m := ite_eq_left rfl
    have ge (k) (hk : k ∈ t.erase j) : g k = f k := ite_eq_right (mem_erase.mp hk).1
    have hg : ∀ k ∈ t, 0 ≤ g k := by
      intro k hk
      by_cases h : k = j
      · rw [h, gj]; linarith [hf i hi]
      · exact (ht k hk).trans_eq (ite_eq_right h : g k = f k).symm
    have hpg : m ^ t.card ≤ ∏ k ∈ t, g k := by
      apply le_of_mul_le_mul_right _ hpos
      refine hprod.trans ?_
      rw [← prod_erase_mul t f hj, ← prod_erase_mul t g hj, prod_congr rfl ge, gj,
        mul_assoc, mul_assoc]
      have h := mul_nonneg (sub_nonneg.mpr hlow.le) (sub_nonneg.mpr hbig.le)
      apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun k hk => ht k (mem_erase.mp hk).2)
      linarith
    have hsum := ih t hsub g hg hpg
    rw [← sum_erase_add t g hj, sum_congr rfl ge, gj] at hsum
    rw [← hc, ← sum_erase_add s f hi, Nat.cast_add, Nat.cast_one]
    change ((t.card : ℚ) + 1) * m ≤ (∑ j ∈ t, f j) + f i
    rw [← sum_erase_add t f hj]
    linarith

end ShuffleSquare.Generations
