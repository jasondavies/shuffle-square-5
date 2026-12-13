module

public import ShuffleSquare.Words

@[expose] public section

/-!
## Finite information about an unbounded queue

For queues of length at least six, store the first three letters,
the last, and the excess over six, capped at six. In particular
`many 6` covers every length from twelve onwards.
-/

namespace ShuffleSquare

inductive View where
  | empty
  | one (a : Letter)
  | two (a b : Letter)
  | three (a b c : Letter)
  | four (a b c d : Letter)
  | five (a b c d e : Letter)
  | many (h : Fin 7) (a b c z : Letter)


def cap (n : Nat) : Fin 7 := ⟨min n 6, by omega⟩

namespace View

def map (f : Letter → Letter) : View → View
  | .empty => .empty
  | .one a => .one (f a)
  | .two a b => .two (f a) (f b)
  | .three a b c => .three (f a) (f b) (f c)
  | .four a b c d => .four (f a) (f b) (f c) (f d)
  | .five a b c d e => .five (f a) (f b) (f c) (f d) (f e)
  | .many h a b c z => .many h (f a) (f b) (f c) (f z)

def push (v : View) (x : Letter) : View :=
  match v with
  | .empty => .one x
  | .one a => .two a x
  | .two a b => .three a b x
  | .three a b c => .four a b c x
  | .four a b c d => .five a b c d x
  | .five a b c _ _ => .many 0 a b c x
  | .many h a b c _ => .many (cap (h.val + 1)) a b c x

def front : View → Letter
  | .one a | .two a _ | .three a _ _ | .four a _ _ _ | .five a _ _ _ _
  | .many _ a _ _ _ => a
  | .empty => 0

def last : View → Letter
  | .one a | .two _ a | .three _ _ a | .four _ _ _ a | .five _ _ _ _ a
  | .many _ _ _ _ a => a
  | .empty => 0

/-- Coefficients of the two kinds of transition, multiplied by 200. -/
def pushCost (v : View) (x : Letter) : Nat := if x = v.last then 50 else 100

def popCost : View → Nat
  | .two a b | .three a b _ | .four a b _ _ | .five a b _ _ _
  | .many _ a b _ _ => if a = b then 800 else 400
  | _ => 400

/-- Possible views after deleting the front, before renaming. -/
def pops : View → List View
  | .empty => []
  | .one _ => [.empty]
  | .two _ b => [.one b]
  | .three _ b c => [.two b c]
  | .four _ b c d => [.three b c d]
  | .five _ b c d e => [.four b c d e]
  | .many h _ b c z =>
    if h = 0 then
      (List.finRange 5).flatMap fun d =>
        (List.finRange 5).map fun e => View.five b c d e z
    else
      let atHeight := fun k => (List.finRange 5).map fun d => View.many k b c d z
      atHeight (cap (h.val - 1)) ++ if h = 6 then atHeight 6 else []

end View

def view : Word → View
  | [] => .empty
  | [a] => .one a
  | [a,b] => .two a b
  | [a,b,c] => .three a b c
  | [a,b,c,d] => .four a b c d
  | [a,b,c,d,e] => .five a b c d e
  | a :: b :: c :: _ :: _ :: f :: t => .many (cap t.length) a b c (t.getLastD f)

private theorem cap_succ (n : ℕ) : cap (n + 1) = cap ((cap n).val + 1) := by
  ext
  simp only [cap]
  omega

theorem view_map (f : Letter → Letter) (q : Word) :
    view (q.map f) = (view q).map f := by
  match q with
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] => rfl
  | a :: b :: c :: d :: e :: g :: t =>
    simp [view, View.map]

theorem view_push (q : Word) (x : Letter) :
    view (q ++ [x]) = (view q).push x := by
  match q with
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] => rfl
  | a :: b :: c :: d :: e :: g :: t =>
    simp [view, View.push, List.getLastD_eq_getLast?, cap_succ t.length]

theorem view_front (a : Letter) (t : Word) : (view (a :: t)).front = a := by
  match t with
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | _ :: _ :: _ :: _ :: _ :: _ => rfl

theorem view_last (a : Letter) (t : Word) : (view (a :: t)).last = t.getLastD a := by
  match t with
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] => rfl
  | _ :: _ :: _ :: _ :: _ :: _ => simp only [view, View.last, List.getLastD_cons]

theorem view_popCost (a b : Letter) (t : Word) :
    (view (a :: b :: t)).popCost = if a = b then 800 else 400 := by
  match t with
  | [] | [_] | [_,_] | [_,_,_] | _ :: _ :: _ :: _ :: _ => rfl

/-- This inclusion justifies charging a maximum for an unknown middle.
There is only one actual pop. The queue can stay at capped height. -/
theorem view_pop (a : Letter) (t : Word) : view t ∈ (view (a :: t)).pops := by
  match t with
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] => exact .head _
  | [b,c,d,e,f] =>
    change View.five b c d e f ∈ (View.many 0 a b c f).pops
    simp [View.pops]
  | b :: c :: d :: e :: f :: g :: u =>
    have hpos : cap (u.length + 1) ≠ 0 := by
      intro h
      have eq := congrArg Fin.val h
      simp only [cap, Fin.val_zero] at eq
      omega
    simp only [view, List.length_cons, List.getLastD_cons, View.pops, ite_eq_right hpos,
      List.mem_append]
    by_cases h : u.length < 6
    · left
      have eq : cap ((cap (u.length + 1)).val - 1) = cap u.length := by
        ext; simp only [cap]; omega
      exact List.mem_map.mpr ⟨d, List.mem_finRange d, by rw [eq]⟩
    · right
      have h1 : cap (u.length + 1) = 6 := by ext; simp [cap]; omega
      have h2 : cap u.length = 6 := by ext; simp [cap]; omega
      rw [ite_eq_left h1]
      exact List.mem_map.mpr ⟨d, List.mem_finRange d, by rw [h2]⟩

end ShuffleSquare
