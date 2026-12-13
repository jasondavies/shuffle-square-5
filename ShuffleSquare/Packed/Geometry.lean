module

public import ShuffleSquare.Packed.Select

@[expose] public section

/-!
# Moving digits of a queue address

The stored letters are a base-five number, most significant first.
A push onto a short queue replaces each digit by five times its
renamed value, then adds the renamed new letter. On long queues we
replace only the last digit and advance the block of 625.
-/

namespace ShuffleSquare.Packed

abbrev Ren := Letter → Letter

def digit (p : Ren) (a : Letter) := (p a).val
def shifted (p : Ren) (a : Letter) := 5 * (p a).val

def map₁ (p : Letter → ℕ) (x : ℕ) := axis 1 p x
def map₂ (p : Letter → ℕ) (x : ℕ) := axis 5 (fun i => 5*p i) (map₁ p x)
def map₃ (p : Letter → ℕ) (x : ℕ) := axis 25 (fun i => 25*p i) (map₂ p x)
def map₄ (p : Letter → ℕ) (x : ℕ) := axis 125 (fun i => 125*p i) (map₃ p x)

theorem map₁_at (p : Letter → ℕ) (x : ℕ) (a : Letter) (h : ℕ) (hh : h ≤ 995) :
    cell (map₁ p x) (a.val + 5*h) = cell x (p a + 5*h) := by
  rw [map₁, axis_at a 0 h]
  · apply congrArg (cell x); omega
  all_goals omega

theorem map₂_at (p : Letter → ℕ) (x : ℕ) (a b : Letter) (h : ℕ) (hh : h ≤ 195)
    (hp : ∀ i, p i ≤ 20) :
    cell (map₂ p x) (b.val + 5*a.val + 25*h) = cell x (p b + 5*p a + 25*h) := by
  have ha := hp a
  rw [map₂, axis_at a b.val h]
  · convert map₁_at p x b (p a + 5*h) (by omega) using 2 <;> omega
  all_goals omega

theorem map₃_at (p : Letter → ℕ) (x : ℕ) (a b c : Letter) (h : ℕ) (hh : h ≤ 35)
    (hp : ∀ i, p i ≤ 20) :
    cell (map₃ p x) (c.val + 5*b.val + 25*a.val + 125*h) =
      cell x (p c + 5*p b + 25*p a + 125*h) := by
  have ha := hp a
  rw [map₃, axis_at a (c.val + 5*b.val) h]
  · convert map₂_at p x b c (p a + 5*h) (by omega) hp using 2 <;> omega
  all_goals omega

theorem map₄_at (p : Letter → ℕ) (x : ℕ) (a b c d : Letter) (h : ℕ) (hh : h ≤ 6)
    (hp : ∀ i, p i ≤ 20) (ha : p a + 5*h ≤ 35) :
    cell (map₄ p x) (d.val + 5*c.val + 25*b.val + 125*a.val + 625*h) =
      cell x (p d + 5*p c + 25*p b + 125*p a + 625*h) := by
  rw [map₄, axis_at a (d.val + 5*c.val + 25*b.val) h]
  · convert map₃_at p x b c d (p a + 5*h) ha hp using 2 <;> omega
  all_goals omega

/-- The push from length five to six drops two letters and appends one. -/
def push₅ (p : Ren) (x : ℕ) (z : Letter) := axis 1 (fun _ => 0)
  (axis 5 (fun _ => 0) (axis 25 (fun i => 5*(p i).val)
    (axis 125 (fun i => 25*(p i).val) (axis 625 (fun i => 125*(p i).val)
      (right x (p z).val)))))

theorem push₅_at (p : Ren) (x : ℕ) (z a b c d e : Letter) :
    cell (push₅ p x z) (e.val + 5*d.val + 25*c.val + 125*b.val + 625*a.val) =
      cell x ((p z).val + 5*(p c).val + 25*(p b).val + 125*(p a).val) := by
  rw [push₅, axis_at e 0 (d.val + 5*c.val + 25*b.val + 125*a.val),
    axis_at d 0 (c.val + 5*b.val + 25*a.val), axis_at c 0 (b.val + 5*a.val),
    axis_at b (5*(p c).val) a.val, axis_at a (5*(p c).val + 25*(p b).val) 0, cell_right]
  · apply congrArg (cell x); omega
  all_goals omega

def pushLong (p : Ren) (x : ℕ) (z : Letter) :=
  axis 1 (fun _ => z.val) (map₄ (digit p) (higher x))

theorem pushLong_at (p : Ren) (x : ℕ) (z a b c d : Letter) (h : Fin 7) :
    cell (pushLong p x z) (d.val + 5*c.val + 25*b.val + 125*a.val + 625*h.val) =
      cell x ((p z).val + 5*(p c).val + 25*(p b).val + 125*(p a).val +
        625*(cap (h.val+1)).val) := by
  rw [pushLong, axis_at d 0 (c.val + 5*b.val + 25*a.val + 125*h.val)]
  · have hmap := map₄_at (digit p) (higher x) a b c z h.val (by omega)
        (by intro i; unfold digit; omega) (by unfold digit; omega)
    unfold digit at hmap
    refine Eq.trans ?_ (hmap.trans (higher_at x _ h (by omega)))
    apply congrArg (cell _)
    omega
  all_goals omega

/-- Broadcast a pop bound indexed by the first two letters and the last
over every possible value of the forgotten middle. -/
def lift₅ (x : ℕ) := axis 5 (fun _ => 0) (axis 25 (fun _ => 0)
  (axis 125 (fun i => 5*i.val) (axis 625 (fun i => 25*i.val) x)))

def lift₄ (x : ℕ) := axis 5 (fun _ => 0)
  (axis 25 (fun i => 5*i.val) (axis 125 (fun i => 25*i.val) x))

theorem lift₅_at (x : ℕ) (a b c d e : Letter) :
    cell (lift₅ x) (e.val + 5*d.val + 25*c.val + 125*b.val + 625*a.val) =
      cell x (e.val + 5*b.val + 25*a.val) := by
  rw [lift₅, axis_at d e.val (c.val + 5*b.val + 25*a.val),
    axis_at c e.val (b.val + 5*a.val), axis_at b e.val a.val,
    axis_at a (e.val + 5*b.val) 0]
  · apply congrArg (cell x); omega
  all_goals omega

theorem lift₄_at (x : ℕ) (a b c d : Letter) (h : Fin 7) :
    cell (lift₄ x) (d.val + 5*c.val + 25*b.val + 125*a.val + 625*h.val) =
      cell x (d.val + 5*b.val + 25*a.val + 625*h.val) := by
  rw [lift₄, axis_at c d.val (b.val + 5*a.val + 25*h.val),
    axis_at b d.val (a.val + 5*h.val), axis_at a (d.val + 5*b.val) h.val]
  · apply congrArg (cell x); omega
  all_goals omega

end ShuffleSquare.Packed
