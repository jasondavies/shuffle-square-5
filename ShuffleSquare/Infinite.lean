module

public import ShuffleSquare.Potential

@[expose] public section

/-! ## An infinite word obtained by choosing a positive child at each step -/

namespace ShuffleSquare.Potential

variable (P : Potential)

theorem can_extend {w : Word} (h : 0 < P.score w) :
    ∃ a : Letter, 0 < P.score (w ++ [a]) := by
  by_contra! bad
  have hsum := (mul_pos rho_pos h).trans_le (P.growth h)
  exact hsum.not_ge (Finset.sum_nonpos (fun a _ => bad a))

/-- Pick the first positive extension in alphabet order. -/
def choose (w : Word) : Letter :=
  ((List.finRange 5).find? fun a => decide (0 < P.score (w ++ [a]))).getD 0

theorem choose_pos {w : Word} (h : 0 < P.score w) : 0 < P.score (w ++ [P.choose w]) := by
  unfold choose
  cases he : (List.finRange 5).find? (fun a => decide (0 < P.score (w ++ [a]))) with
  | none =>
    obtain ⟨a, ha⟩ := P.can_extend h
    have neg := List.find?_eq_none.mp he a (List.mem_finRange a)
    simp [ha] at neg
  | some a =>
    have hp := List.find?_some he
    exact of_decide_eq_true hp

def initial : ℕ → Word
  | 0 => []
  | n + 1 => let w := initial n; w ++ [P.choose w]

theorem initial_live (n : ℕ) : P.Live (P.initial n) := by
  induction n with
  | zero => exact P.live_nil
  | succ n ih => exact P.live_snoc ih (P.choose_pos (P.live_pos ih))

def stream (n : ℕ) : Letter := P.choose (P.initial n)

theorem initial_split (i n : ℕ) :
    P.initial (i + n) =
      P.initial i ++ List.ofFn (fun j : Fin n => P.stream (i + j.val)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ', Nat.add_succ, initial]
    simp only [List.concat_eq_append, Fin.val_castSucc, Fin.val_last, ← List.append_assoc,
      ← ih]
    rfl

theorem avoids : Avoids P.stream := by
  intro i n h
  have hp := P.live_pos (P.initial_live (i + n))
  rw [P.initial_split] at hp
  exact P.no_return hp (h.closed _)

end ShuffleSquare.Potential
