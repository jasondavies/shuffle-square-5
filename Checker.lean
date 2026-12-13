module

@[expose] public section

/-!
## Executable finite check

This module uses only Lean's standard library. The correspondence with the
integer inequalities is proved in ShuffleSquare.Table, and their sufficiency
for avoidance and the counting bound in ShuffleSquare.Soundness.
-/

namespace ShuffleSquare

abbrev Letter := Fin 5
abbrev Word := List Letter

inductive View where
  | empty
  | one (a : Letter)
  | two (a b : Letter)
  | three (a b c : Letter)
  | four (a b c d : Letter)
  | five (a b c d e : Letter)
  | many (h : Fin 7) (a b c z : Letter)
  deriving Repr, DecidableEq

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

structure Table (S : Type) where
  start : S
  next : S → Letter → S
  rename : S → Letter → Letter → Letter
  weight : S → View → Nat

namespace Table

variable {S : Type} (T : Table S)

def after (s : S) (a : Letter) (d : View) : Nat :=
  T.weight (T.next s a) (d.map (T.rename s a))

end Table

def views : List View :=
  let A := List.finRange 5
  let tails := fun f => A.flatMap fun a => A.flatMap fun b => A.flatMap fun c =>
    A.map fun d => f a b c d
  [.empty] ++ A.map View.one ++
    (A.flatMap fun a => A.map (View.two a)) ++
    (A.flatMap fun a => A.flatMap fun b => A.map (View.three a b)) ++
    tails View.four ++
    (A.flatMap fun a => tails (View.five a)) ++
    (List.finRange 7).flatMap (fun h => tails (View.many h))

def sumLetters (f : Letter → Nat) := ((List.finRange 5).map f).sum

def injectiveCheck (f : Letter → Letter) : Bool :=
  (List.finRange 5).all fun a =>
    (List.finRange 5).all fun b => decide (f a = f b → a = b)

namespace Table

variable {n : Nat} (T : Table (Fin n))

def rowOK (s : Fin n) (d : View) : Bool :=
  let pushes := sumLetters fun a => d.pushCost a * T.after s a (d.push a)
  let limit := 707 * T.weight s d
  d.pops.all fun u => decide (pushes + d.popCost * T.after s d.front u ≤ limit)

def stateOK (s : Fin n) : Bool :=
  decide (T.weight s .empty ≤ T.weight T.start .empty) &&
  (List.finRange 5).all (fun a => injectiveCheck (T.rename s a)) &&
  decide (707 * T.weight s .empty + 100 * sumLetters (fun a => T.after s a (.one a))
            ≤ 200 * sumLetters (fun a => T.after s a .empty)) &&
  views.all (T.rowOK s)

def check : Bool :=
  decide (0 < T.weight T.start .empty) && (List.finRange n).all T.stateOK

end Table

namespace Data

/-- One additional state, numbered 1394, absorbs rejected letters. -/
abbrev State := Fin 1395

/-- Each group of five printable ASCII characters holds one natural
in base 85. Any data which passes the checker is a valid witness. -/
def unpack (text : String) : Array Nat := Id.run do
  let buf := text.toUTF8
  let digit := fun i => (buf[i]?.getD 0).toNat - 33
  let mut out := Array.emptyWithCapacity (buf.size / 5)
  for i in [:buf.size / 5] do
    let k := i * 5
    let x := (((digit k * 85 + digit (k+1)) * 85 + digit (k+2)) * 85 +
      digit (k+3)) * 85 + digit (k+4)
    out := out.push x
  return out

/-- Offsets are measured in cells from the start of the weight table. -/
def index (s : Nat) : View → Nat
  | .empty => s
  | .one a => 1394 + 5*s + a.val
  | .two a b => 6*1394 + 25*s + 5*a.val + b.val
  | .three a b c => 31*1394 + 125*s + 25*a.val + 5*b.val + c.val
  | .four a b c d => 156*1394 + 625*s + 125*a.val + 25*b.val + 5*c.val + d.val
  | .five a b c d e =>
      781*1394 + 3125*s + 625*a.val + 125*b.val + 25*c.val + 5*d.val + e.val
  | .many h a b c z =>
      (3906 + 625*h.val)*1394 + 625*s + 125*a.val + 25*b.val + 5*c.val + z.val

def table (text : String) : Table State :=
  let data := unpack text
  let get := fun i => data[i]?.getD 0
  { start := 0
    next := fun s a =>
      if s.val = 1394 then s else Fin.ofNat 1395 (get (30*s.val + 6*a.val))
    rename := fun s a x =>
      if s.val = 1394 then x else Fin.ofNat 5 (get (30*s.val + 6*a.val + x.val + 1))
    weight := fun s d =>
      if s.val = 1394 then 0 else get (30*1394 + index s.val d) }

end Data
end ShuffleSquare
