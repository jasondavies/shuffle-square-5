module

public import ShuffleSquare.Packed.Batch
public import ShuffleSquare.Table

@[expose] public section

/-!
# Certificate format and checks

Each row contains five destination indices and five permutations, followed
by one integer per layer. The long layers share one integer. Their auxiliary
pop bounds use one block of 625 per capped height, with 125 entries in use.
-/

namespace ShuffleSquare.Packed

abbrev State := Fin 1395

structure Row where
  targets : ℕ
  names : ℕ
  v : ℕ
  w₁ : ℕ
  w₂ : ℕ
  w₃ : ℕ
  w₄ : ℕ
  w₅ : ℕ
  long : ℕ
  upper : ℕ

namespace Row

def next (r : Row) (a : Letter) : State :=
  Fin.ofNat 1395 ((r.targets >>> (11 * a.val)) % 2048)

def perm (r : Row) (a b : Letter) : Letter :=
  Fin.ofNat 5 ((r.names >>> (3 * (5 * a.val + b.val))) % 8)

def weight (r : Row) : View → ℕ
  | .empty => value r.v 0
  | .one a => value r.w₁ a.val
  | .two a b => value r.w₂ (b.val + 5*a.val)
  | .three a b c => value r.w₃ (c.val + 5*b.val + 25*a.val)
  | .four a b c d => value r.w₄ (d.val + 5*c.val + 25*b.val + 125*a.val)
  | .five a b c d e => value r.w₅ (e.val + 5*d.val + 25*c.val + 125*b.val + 625*a.val)
  | .many h a b c d => value r.long (d.val + 5*c.val + 25*b.val + 125*a.val + 625*h.val)

def bound (r : Row) (h : Fin 7) (a b z : Letter) :=
  value r.upper (z.val + 5*b.val + 25*a.val + 625*h.val)

def majorizes (r : Row) :=
  covers 3125 r.w₅ (lift₅ r.upper) &&
  covers 4375 r.long (lift₄ (higher r.upper))

variable (r : Row) (t : Letter → Row)

def after (a : Letter) (d : View) := (t a).weight (d.map (r.perm a))

def initial :=
  decide (3537 * r.weight .empty + 500 * plusFive (fun a => r.after t a (.one a))
    ≤ 1000 * plusFive (fun a => r.after t a .empty))

def one := batch 5 r.w₁
  (fun a => map₁ (shifted (r.perm a)) (right (t a).w₂ (r.perm a a).val))
  (select 1 (fun b => ((t b).v, 0))) 0

def two := batch 25 r.w₂
  (fun a => map₂ (shifted (r.perm a)) (right (t a).w₃ (r.perm a a).val))
  (select 5 (fun b => (map₁ (digit (r.perm b)) (t b).w₁, 0))) (pairMask 1)

def three := batch 125 r.w₃
  (fun a => map₃ (shifted (r.perm a)) (right (t a).w₄ (r.perm a a).val))
  (select 25 (fun b => (map₂ (digit (r.perm b)) (t b).w₂, 0))) (pairMask 5)

def four := batch 625 r.w₄
  (fun a => map₄ (shifted (r.perm a)) (right (t a).w₅ (r.perm a a).val))
  (select 125 (fun b => (map₃ (digit (r.perm b)) (t b).w₃, 0))) (pairMask 25)

def five := batch 3125 r.w₅
  (fun a => push₅ (r.perm a) (t a).long a)
  (select 625 (fun b => (map₄ (digit (r.perm b)) (t b).w₄, 0))) (pairMask 125)

def many := batch 4375 r.long
  (fun a => pushLong (r.perm a) (t a).long a)
  (select 125 (fun b => (map₃ (digit (r.perm b)) (t b).upper, 0))) (pairMask 25)

/-- All descriptor inequalities for one state. -/
def inner := r.one t && r.two t && r.three t && r.four t && r.five t && r.many t

end Row

abbrev Rows := State → Row

def table (w : Rows) : Table State where
  start := 0
  next s := (w s).next
  rename s := (w s).perm
  weight s := (w s).weight

def injectiveCheck (f : Letter → Letter) : Bool :=
  (List.finRange 5).all fun a =>
    (List.finRange 5).all fun b => decide (f a = f b → a = b)

def checkAt (w : Rows) (s : State) :=
  let r := w s
  let t := fun a => w (r.next a)
  decide (0 < (w 0).weight .empty) &&
  decide (r.weight .empty ≤ (w 0).weight .empty) &&
  (List.finRange 5).all (fun a => injectiveCheck (r.perm a)) &&
  r.initial t && r.majorizes && r.inner t

end ShuffleSquare.Packed
