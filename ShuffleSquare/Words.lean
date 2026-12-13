module

public import Mathlib.Data.List.Infix
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Fintype.Pi

@[expose] public section

/-!
## Shuffle squares and unfinished shuffles

The definition of a shuffle uses only order-preserving interleaving.
The list of queues below is used to prove avoidance, not to define it.
-/

namespace ShuffleSquare

abbrev Letter := Fin 5
abbrev Word := List Letter

/-- `Shuffle x y w` assigns each position in `w` to one of the two words,
preserving the order in each. The constructors append the last position. -/
inductive Shuffle : Word → Word → Word → Prop where
  | nil : Shuffle [] [] []
  | left {x y w} (a : Letter) : Shuffle x y w → Shuffle (x ++ [a]) y (w ++ [a])
  | right {x y w} (a : Letter) : Shuffle x y w → Shuffle x (y ++ [a]) (w ++ [a])

def IsSquare (u : Word) : Prop := u ≠ [] ∧ ∃ x, Shuffle x x u

/-- No nonempty contiguous factor is an interleaving of two equal words. -/
def Free (w : Word) : Prop := ∀ u : Word, u <:+: w → ¬IsSquare u

/-- The number of *labelled* words of length `n` that avoid shuffle squares. -/
noncomputable def count (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun x : Fin n → Letter => Free (List.ofFn x)).card

def Avoids (f : ℕ → Letter) : Prop :=
  ∀ i n : ℕ, ¬IsSquare (List.ofFn fun j : Fin n => f (i + j.val))

/-- On reading `a`, it may join the longer copy, or catch up by one
position in the shorter copy if the front agrees. -/
def moves (a : Letter) : Word → List Word
  | [] => []
  | b :: t => ((b :: t) ++ [a]) :: (if a = b then [t] else [])

/-- Start a new shuffle and advance all those already in progress. -/
def extend (qs : List Word) (a : Letter) : List Word :=
  [a] :: qs.flatMap (moves a)

def pending (w : Word) : List Word := w.foldl extend []

@[simp] theorem pending_nil : pending [] = [] := rfl

@[simp] theorem pending_snoc (w : Word) (a : Letter) :
    pending (w ++ [a]) = extend (pending w) a := by
  simp [pending, List.foldl_append]

private def Tracked (p w x y : Word) : Prop :=
  ∀ q : Word, x = y ++ q ∨ y = x ++ q →
    (w = [] ∧ q = []) ∨ q ∈ pending (p ++ w)

private theorem Tracked.symm {p w x y : Word} (h : Tracked p w x y) :
    Tracked p w y x := fun q e => h q e.symm

private theorem Tracked.snoc {p w x y : Word} (h : Tracked p w x y) (a : Letter) :
    Tracked p (w ++ [a]) (x ++ [a]) y := by
  intro q e
  right
  rw [← List.append_assoc, pending_snoc]
  have pop : ∀ t : Word, y = x ++ (a :: t) → t ∈ extend (pending (p ++ w)) a := by
    intro t he
    have hm := (h (a :: t) (.inr he)).resolve_left (by simp)
    exact List.mem_cons.mpr (.inr (List.mem_flatMap.mpr ⟨_, hm, by simp [moves]⟩))
  rcases e with e | e
  · cases q using List.reverseRecOn with
    | nil => exact pop [] (by simpa using e.symm)
    | append_singleton qs b =>
      rw [← List.append_assoc] at e
      obtain ⟨hxy, hab⟩ := List.append_inj' e (by simp)
      have : a = b := by simpa using hab
      subst b
      cases qs with
      | nil => exact .head _
      | cons c cs =>
        have hm := (h (c :: cs) (.inl hxy)).resolve_left (by simp)
        exact List.mem_cons.mpr (.inr (List.mem_flatMap.mpr ⟨_, hm, by simp [moves]⟩))
  · exact pop q (by simpa using e)

private theorem tracked {x y w : Word} (s : Shuffle x y w) (p : Word) : Tracked p w x y := by
  induction s with
  | nil => intro q e; left; simpa using e
  | left a _ ih => exact ih.snoc a
  | right a _ ih => exact (ih.symm.snoc a).symm

/-- A shuffle-square suffix always registers a return to an empty queue.
Ties before the end are harmless, as we start a new queue at every position. -/
theorem IsSquare.closed {u : Word} (h : IsSquare u) (p : Word) :
    [] ∈ pending (p ++ u) := by
  obtain ⟨hne, x, hs⟩ := h
  exact (tracked hs p [] (.inl (by simp))).resolve_left fun e => hne e.1

end ShuffleSquare
