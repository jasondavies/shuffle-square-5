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

structure Table (S : Type) where
  start : S
  next : S → Letter → S
  rename : S → Letter → Letter → Letter
  weight : S → View → Nat

namespace Table

variable {S : Type} (T : Table S)

def after (s : S) (a : Letter) (d : View) : Nat :=
  T.weight (T.next s a) (d.map (T.rename s a))

/-- The inner inequality is checked for each possible result of one pop.
This is equivalent to using the maximum of the successor weights. -/
structure Valid : Prop where
  positive : 0 < T.weight T.start .empty
  bounded : ∀ s, T.weight s .empty ≤ T.weight T.start .empty
  perm : ∀ s a, Function.Bijective (T.rename s a)
  outer : ∀ s, 3537 * T.weight s .empty + 500 * (∑ a, T.after s a (.one a)) ≤
    1000 * (∑ a, T.after s a .empty)
  inner : ∀ s (d : View), ∀ u ∈ d.pops,
    (∑ a, d.pushCost a * T.after s a (d.push a)) +
       d.popCost * T.after s d.front u ≤ 707 * T.weight s d

end Table

end ShuffleSquare
