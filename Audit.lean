import ShuffleSquare
import Lean.Util.CollectAxioms

-- Fail the build if a proof introduces any further axiom, even indirectly.
open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``ShuffleSquare.Packed.exists_checked, ``ShuffleSquare.Packed.valid,
      ``ShuffleSquare.Table.Valid.conclusion, ``ShuffleSquare.count_lower_bound,
      ``ShuffleSquare.five_avoidable, ``ShuffleSquare.primitive_avoidable,
      ``ShuffleSquare.five_avoidable_positions, ``ShuffleSquare.generation_rule] do
    let axioms ← collectAxioms name
    logInfo m!"{name} depends on {axioms.toList}"
    for ax in axioms do
      unless allowed.contains ax do
        throwError m!"Unexpected axiom {ax} in {name}"
