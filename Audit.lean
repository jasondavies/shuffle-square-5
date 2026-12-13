import ShuffleSquare
import Lean.Util.CollectAxioms

-- Fail the build if a proof introduces any further axiom, even indirectly.
open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``ShuffleSquare.Packed.exists_checked, ``ShuffleSquare.Packed.valid,
      ``ShuffleSquare.Table.Valid.conclusion, ``ShuffleSquare.count_lower_bound,
      ``ShuffleSquare.five_avoidable, ``ShuffleSquare.primitive_avoidable,
      ``ShuffleSquare.five_avoidable_positions, ``ShuffleSquare.generation_rule,
      ``ShuffleSquare.Automata.evalScore_eq, ``ShuffleSquare.automaton_rule,
      ``ShuffleSquare.automata_size, ``ShuffleSquare.indexed_words,
      ``ShuffleSquare.Automata.Mix.weights,
      ``ShuffleSquare.Automata.share_phases, ``ShuffleSquare.Automata.summary_step,
      ``ShuffleSquare.Automata.reset_terminal, ``ShuffleSquare.Automata.trail_same,
      ``ShuffleSquare.Automata.trail_step, ``ShuffleSquare.Automata.trail_end,
      ``ShuffleSquare.Automata.integer_row, ``ShuffleSquare.Automata.integer_score,
      ``ShuffleSquare.Automata.scaled_mass] do
    let axioms ← collectAxioms name
    logInfo m!"{name} depends on {axioms.toList}"
    for ax in axioms do
      unless allowed.contains ax do
        throwError m!"Unexpected axiom {ax} in {name}"
