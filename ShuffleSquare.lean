module

public import ShuffleSquare.Automata.Arithmetic
public import ShuffleSquare.Automata.Weight
public import ShuffleSquare.Computable
public import ShuffleSquare.Index
public import ShuffleSquare.Certificate
public import ShuffleSquare.Packed.Sound
public import Mathlib.Data.List.FinRange

@[expose] public section

/-! # Shuffle Squares Are 5-Avoidable -/

namespace ShuffleSquare

/-- Existence of an integer table meeting all hypotheses of the counting argument. -/
theorem valid_table : ∃ T : Table Packed.State, T.Valid := by
  obtain ⟨w, h⟩ := Packed.exists_checked
  exact ⟨Packed.table w, Packed.valid h⟩

/-- Every length admits at least `(3537/1000)^n` shuffle-square-free words on five letters. -/
theorem count_lower_bound (n : ℕ) : (3537 / 1000 : ℚ) ^ n ≤ (count n : ℚ) := by
  obtain ⟨_, h⟩ := valid_table
  exact h.conclusion.1 n

/-- There is an infinite word on five letters with no nonempty shuffle-square factor. -/
theorem five_avoidable : ∃ f : ℕ → Fin 5, Avoids f := by
  obtain ⟨_, h⟩ := valid_table
  exact h.conclusion.2

/-- The construction gives a primitive recursive infinite word. -/
theorem primitive_avoidable : ∃ f : ℕ → Fin 5, Primrec f ∧ Avoids f := by
  obtain ⟨_, h⟩ := valid_table
  exact ⟨h.potential.stream, h.primitive, h.potential.avoids⟩

/-- The second rule in the manuscript, with periodic queue replacements.
Here we score the weighted histories directly. -/
theorem generation_rule :
    ∃ (T : Table Packed.State) (h : T.Valid),
      Avoids (Greedy.stream (Generations.score h.potential)) := by
  obtain ⟨T, h⟩ := valid_table
  exact ⟨T, h, Generations.avoids h⟩

/-- Evaluating the rows at all cuts gives the same safe rule. -/
theorem automaton_rule :
    ∃ (T : Table Packed.State) (h : T.Valid),
      Avoids (Greedy.stream (Automata.evalScore h.potential)) := by
  obtain ⟨T, h⟩ := valid_table
  have he : Automata.evalScore h.potential = Generations.score h.potential :=
    funext (Automata.evalScore_eq h.potential)
  exact ⟨T, h, by rw [he]; exact Generations.avoids h⟩

/-- Every row of the recurrence has a polynomial-size acyclic weighted
automaton. The exponent here measures just the vertex count. -/
theorem automata_size :
    ∃ C : ℕ, ∀ (w : Word) (t : ℕ), t ≤ w.length → ∀ c : Generations.Phase,
      Automata.Fits w.length (C * (w.length+1)^3000) (Automata.row w t c) :=
  ⟨(Automata.alphabetFactor+3)^Generations.K,
    fun w _ ht c => Automata.row_bound w c ht⟩

/-- Each index below the rounded-up lower bound gives a different free
word of the prescribed length. Reading that word recovers its index. -/
theorem indexed_words :
    ∃ (T : Table Packed.State) (h : T.Valid), ∀ n i : ℕ,
      i < ⌈(3537 / 1000 : ℚ)^n⌉₊ →
      let w := Index.encode h.potential [] n i
      w.length = n ∧ Free w ∧ Index.readIndex h.potential [] w = i := by
  obtain ⟨T, h⟩ := valid_table
  exact ⟨T, h, Index.from_empty h.potential (Generations.stable_table h)⟩

private theorem partition_shuffle {n : ℕ} (xs : List (Fin n)) (color : Fin n → Bool)
    (letter : Fin n → Letter) :
    Shuffle ((xs.filter color).map letter)
      ((xs.filter fun j => !color j).map letter) (xs.map letter) := by
  induction xs using List.reverseRecOn with
  | nil => exact .nil
  | append_singleton xs j ih =>
    cases h : color j
    · simpa [List.filter_append, h] using Shuffle.right (letter j) ih
    · simpa [List.filter_append, h] using Shuffle.left (letter j) ih

/-- In every nonempty interval, any partition of the positions into two
colors gives *different* words when each color is read in order. -/
theorem five_avoidable_positions :
    ∃ f : ℕ → Fin 5, Primrec f ∧ ∀ (i n : ℕ), 0 < n → ∀ color : Fin n → Bool,
      ((List.finRange n).filter color).map (fun j => f (i + j.val)) ≠
      ((List.finRange n).filter fun j => !color j).map (fun j => f (i + j.val)) := by
  obtain ⟨f, hp, ha⟩ := primitive_avoidable
  refine ⟨f, hp, ?_⟩
  intro i n hn color h
  apply ha i n
  refine ⟨fun he => ?_, ?_⟩
  · have hl := congrArg List.length he
    simp [hn.ne'] at hl
  · have hs := partition_shuffle (List.finRange n) color (fun j => f (i + j.val))
    rw [h] at hs
    rw [List.ofFn_eq_map]
    exact ⟨_, hs⟩

end ShuffleSquare
