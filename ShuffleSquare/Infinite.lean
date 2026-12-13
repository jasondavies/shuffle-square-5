module

public import ShuffleSquare.Potential

@[expose] public section

/-! ## Choose the least positive child, for either score in the paper. -/

namespace ShuffleSquare
namespace Greedy

variable (score : Word → ℚ)

def choose (w : Word) : Letter :=
  ((List.finRange 5).find? fun a => decide (0 < score (w ++ [a]))).getD 0

def initial : ℕ → Word
  | 0 => []
  | n + 1 => let w := initial n; w ++ [choose score w]

def stream (n : ℕ) : Letter := choose score (initial score n)

theorem initial_split (i n : ℕ) :
    initial score (i + n) =
      initial score i ++ List.ofFn (fun j : Fin n => stream score (i + j.val)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ', Nat.add_succ, initial]
    simp only [List.concat_eq_append, Fin.val_castSucc, Fin.val_last, ← List.append_assoc,
      ← ih]
    rfl

theorem avoids (start : 0 < score []) (growth : ∀ w, 0 < score w →
    rate * score w ≤ ∑ a : Letter, score (w ++ [a]))
    (safe : ∀ w, 0 < score w → [] ∉ pending w) : Avoids (stream score) := by
  have step (w : Word) (h : 0 < score w) : 0 < score (w ++ [choose score w]) := by
    unfold choose
    cases he : (List.finRange 5).find? (fun a => decide (0 < score (w ++ [a]))) with
    | none =>
      have bad (a : Letter) : score (w ++ [a]) ≤ 0 := by
        simpa using List.find?_eq_none.mp he a (List.mem_finRange a)
      exact ((mul_pos rate_pos h).trans_le (growth w h)).not_ge
        (Finset.sum_nonpos (fun a _ => bad a)) |>.elim
    | some a =>
      have hp := List.find?_some he
      exact of_decide_eq_true hp
  have live (n : ℕ) : 0 < score (initial score n) := by
    induction n with
    | zero => exact start
    | succ n ih => exact step _ ih
  intro i n h
  have hp := live (i+n)
  rw [initial_split] at hp
  exact safe _ hp (h.closed _)

end Greedy

namespace Potential

abbrev stream (P : Potential) := Greedy.stream P.score

theorem avoids (P : Potential) : Avoids P.stream :=
  Greedy.avoids _ (by rw [P.score_nil]; exact P.start) (fun _ => P.growth) (fun _ => P.no_return)

end Potential
end ShuffleSquare
