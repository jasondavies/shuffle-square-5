module

public import ShuffleSquare.Generations.Growth
public import ShuffleSquare.Generations.Mean

@[expose] public section

/-!
# Paying for replacements

The proof uses all phases together. Exactly one phase incurs a loss at
each handoff. The product of the surviving charges therefore loses at
most a factor five per letter in the new generation.
-/

namespace ShuffleSquare.Generations
open Finset
noncomputable section

theorem handoff_prod (q : Word) (f : Word → Phase → ℚ) (h : ∀ r i, 0 ≤ f r i) :
    (∏ c, f q c) ≤ (∏ c, handoff q c f) * 5 ^ q.length := by
  have he (g : Phase → ℚ) : (∏ c, g (turn c)) = ∏ c, g c :=
    Fintype.prod_equiv turn _ _ fun _ => rfl
  let loss (c : Phase) : ℚ := if c = 0 then 5 ^ q.length else 1
  have hl : (∏ c, loss (turn c)) = 5 ^ q.length := by
    rw [he]
    simp [loss]
  rw [← he (f q), ← hl, ← prod_mul_distrib]
  apply prod_le_prod₀ (fun i _ => h _ _)
  intro c _
  unfold handoff loss
  by_cases hc : turn c = 0
  · rw [ite_eq_left hc, ite_eq_left hc]
    exact (div_le_iff₀ (by positivity)).mp (reset_keeps q fun r => h r (turn c))
  · rw [ite_eq_right hc, ite_eq_right hc, mul_one]

variable (P : Potential) (w u : Word)

def amount (x y : Word) := ∏ c : Phase, run P w u x y c

private theorem per_phase (x y : Word) (f : Phase → ℚ) (hf : ∀ c, 0 ≤ f c)
    (h : ∀ c, beta * f c ≤ run P w u x y c) :
    gain * (∏ c, f c) ≤ amount P w u x y := by
  have t := prod_le_prod₀ (s := univ) (fun c _ => mul_nonneg beta_pos.le (hf c))
    (fun c _ => h c)
  simpa only [prod_mul_distrib, prod_const, card_univ, Phase, Fintype.card_fin,
    gain, amount] using t

theorem push_prod (x y : Word) (b a : Letter) :
    gain * amount P w u (b::x) (y ++ [a]) ≤ amount P w (a::u) (b::x) y := by
  apply per_phase _ _ _ _ _ _ (run_nonneg P _ _ _ _)
  intro c
  rw [run]
  apply mul_le_mul_of_nonneg_left _ beta_pos.le
  apply le_add_of_nonneg_right
  split
  · exact pop_nonneg _ _ _ (run_nonneg P w u)
  · exact le_rfl

theorem pop_prod (x y : Word) (b : Letter) :
    gain * (∏ c, pop x y c (run P w u)) ≤ amount P w (b::u) (b::x) y := by
  apply per_phase _ _ _ _ _ _ (fun c => pop_nonneg x y c (run_nonneg P w u))
  intro c
  simp only [run]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (run_nonneg P _ _ _ _ _)) beta_pos.le

/-- A generation of size h was paid for by h pushes and will itself
be popped h times. The two factors of gain cover the replacement. -/
theorem exchange (y : Word)
    (ih : (P.budget w)^K * gain^y.length ≤ amount P w u y []) :
    (P.budget w)^K ≤ (∏ c, pop [] y c (run P w u)) * gain^y.length := by
  have hb : 0 ≤ P.budget w := (P.nonneg w []).trans_eq (P.terminal w)
  have ht := handoff_prod y (fun r i => run P w u r [] i)
    (fun r i => run_nonneg P w u r [] i)
  have hc : amount P w u y [] ≤ (∏ c, pop [] y c (run P w u)) * 5^y.length := ht
  apply le_of_mul_le_mul_right _ (show 0 < (5 : ℚ)^y.length by positivity)
  calc
    _ ≤ (P.budget w)^K * (gain^2)^y.length :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by decide) five_le_gain_sq _) (pow_nonneg hb _)
    _ = (P.budget w)^K * gain^y.length * gain^y.length := by
      rw [← pow_mul, Nat.mul_comm 2, pow_mul, pow_two, mul_assoc]
    _ ≤ ((∏ c, pop [] y c (run P w u)) * 5^y.length) * gain^y.length :=
      mul_le_mul_of_nonneg_right (ih.trans hc) (pow_nonneg gain_pos.le _)
    _ = _ := by rw [mul_right_comm]

end
end ShuffleSquare.Generations
