module

public import ShuffleSquare.Automata.Scaling
public import ShuffleSquare.Automata.Evaluation
public import ShuffleSquare.Automata.Summaries

@[expose] public section

/-!
# Exact comparison of the modified score

A queue of length at most n has scale denominator dividing 4^n. Together
with the integer scaled rows this clears every remaining denominator,
including charges from unfinished generations.
-/

namespace ShuffleSquare.Automata
open Generations Finset
noncomputable section

theorem whole_fee {S : Type} {T : Table S} (h : T.Valid) (w q : Word)
    {n : ℕ} (hq : q.length ≤ n) : Whole (4^n * h.potential.fee w q) := by
  change Whole (4^n * T.fee w q)
  rw [Table.fee, Table.value, phi_map _ (h.names w).injective, phi_eq, ← mul_assoc]
  refine Whole.mul ?_ ⟨_, rfl⟩
  have hl := ties_le q
  have he : (4 : ℚ)^n = 2^(2*n - (q.length + ties q)) * 2^(q.length + ties q) := by
    rw [← pow_add, Nat.sub_add_cancel (by omega), pow_mul]
    norm_num
  rw [he, mul_assoc, mul_div_cancel₀ _ (by positivity : (2 : ℚ)^(q.length + ties q) ≠ 0),
    mul_one]
  exact (show Whole 2 from ⟨2, by norm_num⟩).pow _

theorem whole_trail {S : Type} {T : Table S} (h : T.Valid) (w u x y : Word)
    {n : ℕ} (hl : x.length + y.length + u.length ≤ n) :
    Whole (D^u.length * 4^n * trail h.potential w u y x) := by
  induction u generalizing x y with
  | nil =>
    simp only [List.length_nil, pow_zero, one_mul, trail]
    split
    · rw [mul_zero]; exact whole_zero
    · exact whole_fee h w _ (by simp; simpa using hl)
  | cons a u ih =>
    simp only [List.length_cons] at hl
    rw [List.length_cons, trail, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    have he (p q : ℚ) :
        D^(u.length+1) * 4^n * (beta * (p + q)) =
          B * (D^u.length * 4^n * p + D^u.length * 4^n * q) := by
      rw [← D_beta, pow_succ]
      ring
    rw [he]
    refine whole_B.mul ((ih x (y ++ [a]) (by simp; omega)).add ?_)
    cases x with
    | nil => rw [read, mul_zero]; exact whole_zero
    | cons b t =>
      rw [read]
      split
      · exact ih t y (by simp at hl; omega)
      · rw [mul_zero]; exact whole_zero

variable {S : Type} {T : Table S} (h : T.Valid) (w : Word)

theorem whole_final (j : ℕ) (hj : j ≤ w.length) (c : Phase) :
    Whole (D^w.length * 4^w.length * row w j c (finalPayoff h.potential w j)) := by
  have he : D^w.length * 4^w.length =
      D^(w.drop j).length * 4^w.length * D^j := by
    rw [List.length_drop, mul_right_comm, ← pow_add, Nat.sub_add_cancel hj]
  rw [he, mul_assoc, ← smul_eq_mul (D^j), ← LinearMap.smul_apply, ← smul_eq_mul,
    ← map_smul]
  have hs := (row_size w c (le_refl j)).short.scale (D^j)
  refine (integer_row w j c).bounded hs _ ?_
  intro x hx
  rw [Pi.smul_apply, smul_eq_mul, finalPayoff]
  split
  · subst j
    rw [List.drop_length, List.length_nil, pow_zero, one_mul]
    exact whole_fee h w x hx
  · exact whole_trail h w _ _ _ (by simp; omega)

/-- The exact integer test performed by the polynomial construction. -/
theorem integer_score :
    ∃ z : ℤ, (K : ℚ) * D^w.length * 4^w.length * evalScore h.potential w = z := by
  have hv : Whole ((K : ℚ) * D^w.length * 4^w.length * h.potential.budget w) := by
    rw [mul_assoc]
    exact ((show Whole (K : ℚ) from ⟨K, rfl⟩).mul (whole_D.pow _)).mul
      (whole_fee h w [] (Nat.zero_le _))
  have hc : Whole ((K : ℚ) * D^w.length * 4^w.length * evalCost h.potential w) := by
    rw [evalCost, mul_assoc (K : ℚ), mul_comm (K : ℚ), mul_assoc,
      mul_div_cancel₀ _ (by positivity : (K : ℚ) ≠ 0), mul_sum]
    refine whole_sum _ _ fun j hj => ?_
    rw [mul_sum]
    exact whole_sum _ _ fun c _ => whole_final h w j (Nat.le_of_lt_succ (mem_range.mp hj)) c
  obtain ⟨v, hv⟩ := hv
  obtain ⟨d, hd⟩ := hc
  refine ⟨(v : ℤ) - (d : ℤ), ?_⟩
  rw [evalScore, mul_sub, hv, hd]
  simp

end
end ShuffleSquare.Automata
