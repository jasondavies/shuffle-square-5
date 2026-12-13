module

public import ShuffleSquare.Soundness
public import ShuffleSquare.Certificate
public import ShuffleSquare.Packed.Sound

@[expose] public section

/-! # Shuffle Squares Are 5-Avoidable -/

namespace ShuffleSquare

/-- Existence of an integer table meeting all hypotheses of the counting argument. -/
theorem valid_table : ∃ T : Table Packed.State, T.Valid := by
  obtain ⟨w, h⟩ := Packed.exists_checked
  exact ⟨Packed.table w, Packed.valid h⟩

/-- Every length admits at least `(707/200)^n` shuffle-square-free words on five letters. -/
theorem count_lower_bound (n : ℕ) : (707 / 200 : ℚ) ^ n ≤ (count n : ℚ) := by
  obtain ⟨_, h⟩ := valid_table
  exact h.conclusion.1 n

/-- There is an infinite word on five letters with no nonempty shuffle-square factor. -/
theorem five_avoidable : ∃ f : ℕ → Fin 5, Avoids f := by
  obtain ⟨_, h⟩ := valid_table
  exact h.conclusion.2

end ShuffleSquare
