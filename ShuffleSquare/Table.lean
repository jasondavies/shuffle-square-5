module

public import ShuffleSquare.View
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
## The finite certificate

Any transition table suffices. Rejected letters can be sent to a
state of weight zero. There is no hypothesis about which patterns
the automaton recognizes.
-/

namespace ShuffleSquare

namespace Table

variable {S : Type} (T : Table S)

/-- The inner inequality is checked for each possible result of one pop.
This is equivalent to using the maximum of the successor weights. -/
structure Valid : Prop where
  positive : 0 < T.weight T.start .empty
  bounded : ∀ s, T.weight s .empty ≤ T.weight T.start .empty
  perm : ∀ s a, Function.Bijective (T.rename s a)
  outer : ∀ s, 707 * T.weight s .empty + 100 * (∑ a, T.after s a (.one a)) ≤
    200 * (∑ a, T.after s a .empty)
  inner : ∀ s (d : View), ∀ u ∈ d.pops,
    (∑ a, d.pushCost a * T.after s a (d.push a)) +
       d.popCost * T.after s d.front u ≤ 707 * T.weight s d

end Table

private theorem mem_views (d : View) : d ∈ views := by
  cases d <;> simp [views]

private theorem sumLetters_eq (f : Letter → ℕ) : sumLetters f = ∑ a, f a :=
  (Fin.sum_univ_def f).symm

private theorem checked_perm {f : Letter → Letter} (h : injectiveCheck f = true) :
    Function.Bijective f := by
  simp only [injectiveCheck, List.all_eq_true, List.mem_finRange, forall_const,
    decide_eq_true_eq] at h
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b => h a b, rfl⟩

/-- Correctness of the executable checker on *every* input table. -/
theorem Table.check_sound {n : ℕ} {T : Table (Fin n)} (ok : T.check = true) :
    T.Valid := by
  simp only [Table.check, Table.stateOK, Table.rowOK, Bool.and_eq_true, decide_eq_true_eq,
    sumLetters_eq, List.all_eq_true, List.mem_finRange, forall_const] at ok
  obtain ⟨h0, h⟩ := ok
  exact ⟨h0, fun s => (h s).1.1.1, fun s a => checked_perm ((h s).1.1.2 a),
    fun s => (h s).1.2, fun s d => (h s).2 d (mem_views d)⟩

end ShuffleSquare
