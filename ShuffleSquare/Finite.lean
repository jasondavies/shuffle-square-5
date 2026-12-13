module

public import ShuffleSquare.View
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.DeriveFintype

@[expose] public section

/-! The same finite set of descriptors is used for both construction rules. -/

namespace ShuffleSquare

deriving instance Fintype for View

end ShuffleSquare
