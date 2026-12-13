module

public import ShuffleSquare.Packed.Majorant

@[expose] public section

/-! Decode the batches for all heights, including the seven long layers. -/

namespace ShuffleSquare.Packed.Row

variable {r : Row} {t : Letter → Row}

def Inequality (r : Row) (t : Letter → Row) (d : View) (payment : ℕ) : Prop :=
  (∑ x, d.pushCost x * r.after t x (d.push x)) + d.popCost * payment ≤ 707 * r.weight d

theorem one_ok (ok : r.one t = true) (a : Letter) :
    r.Inequality t (.one a) (r.after t a .empty) := by
  let d := View.one a
  unfold one at ok
  have hb := batch_at (i := a.val) (h := 0) d ok (by decide) a.isLt (by simp [d, View.last])
    (.inl ⟨rfl, by simp [cell_eq]⟩)
  refine le_trans (le_of_eq ?_) hb
  congr 1
  · apply Finset.sum_congr rfl
    intro x _
    congr 1
    simp only [after, View.push, View.map, weight]
    symm
    apply value_of_cell (by omega) (by omega)
    have hx := map₁_at (shifted (r.perm x)) (right (t x).w₂ (r.perm x x).val) a 0 (by decide)
    simpa [cell_right, shifted, add_comm] using hx
  · congr 1
    change value (t a).v 0 = _
    symm
    apply value_of_cell (by omega) (by decide)
    rw [source_at a 0 0] <;> first | rfl | omega

theorem two_ok (ok : r.two t = true) (a b : Letter) :
    r.Inequality t (.two a b) (r.after t a (.one b)) := by
  unfold two at ok
  have hm := pairMask_at 1 0 0 a b (by decide) (by decide) (by omega)
  simp only [zero_add, one_mul, mul_one, mul_zero, add_zero] at hm
  have hb := batch_at (i := b.val + 5*a.val) (h := a.val) (.two a b) ok
    (by decide) (by omega) rfl (by rw [hm, View.popCost]; split <;> simp)
  refine le_trans (le_of_eq ?_) hb
  congr 1
  · apply Finset.sum_congr rfl
    intro x _
    congr 1
    simp only [after, View.push, View.map, weight]
    symm
    apply value_of_cell (by omega) (by omega)
    have hx := map₂_at (shifted (r.perm x)) (right (t x).w₃ (r.perm x x).val) a b 0
      (by decide) (by intro i; unfold shifted; omega)
    simp only [shifted, mul_zero, add_zero, cell_right] at hx
    rw [hx]
    apply congrArg (cell _); omega
  · congr 1
    simp only [after, View.map, weight]
    symm
    apply value_of_cell (by omega) (by omega)
    rw [source_at a b.val 0]
    · simpa [digit] using map₁_at (digit (r.perm a)) (t a).w₁ b 0 (by decide)
    all_goals omega

theorem three_ok (ok : r.three t = true) (a b c : Letter) :
    r.Inequality t (.three a b c) (r.after t a (.two b c)) := by
  unfold three at ok
  have hm := pairMask_at 5 c.val 0 a b (by omega) (by decide) (by omega)
  simp only [mul_zero, add_zero] at hm
  have hb := batch_at (i := c.val + 5*b.val + 25*a.val) (h := b.val + 5*a.val)
    (.three a b c) ok (by decide) (by omega) (by rw [View.last]; omega)
    (by rw [hm, View.popCost]; split <;> simp)
  refine le_trans (le_of_eq ?_) hb
  congr 1
  · apply Finset.sum_congr rfl
    intro x _
    congr 1
    simp only [after, View.push, View.map, weight]
    symm
    apply value_of_cell (by omega) (by omega)
    have hx := map₃_at (shifted (r.perm x)) (right (t x).w₄ (r.perm x x).val) a b c 0
      (by decide) (by intro i; unfold shifted; omega)
    simp only [shifted, mul_zero, add_zero, cell_right] at hx
    rw [hx]
    apply congrArg (cell _); omega
  · congr 1
    simp only [after, View.map, weight]
    symm
    apply value_of_cell (by omega) (by omega)
    rw [source_at a (c.val + 5*b.val) 0]
    · simpa [digit] using map₂_at (digit (r.perm a)) (t a).w₂ b c 0
        (by decide) (by intro i; unfold digit; omega)
    all_goals omega

theorem four_ok (ok : r.four t = true) (a b c d : Letter) :
    r.Inequality t (.four a b c d) (r.after t a (.three b c d)) := by
  unfold four at ok
  have hm := pairMask_at 25 (d.val + 5*c.val) 0 a b (by omega) (by decide) (by omega)
  simp only [mul_zero, add_zero] at hm
  have hb := batch_at (i := d.val + 5*c.val + 25*b.val + 125*a.val)
    (h := c.val + 5*b.val + 25*a.val) (.four a b c d) ok (by decide) (by omega)
    (by rw [View.last]; omega) (by rw [hm, View.popCost]; split <;> simp)
  refine le_trans (le_of_eq ?_) hb
  congr 1
  · apply Finset.sum_congr rfl
    intro x _
    congr 1
    simp only [after, View.push, View.map, weight]
    symm
    apply value_of_cell (by omega) (by omega)
    have hx := map₄_at (shifted (r.perm x)) (right (t x).w₅ (r.perm x x).val) a b c d 0
      (by decide) (by intro i; unfold shifted; omega) (by unfold shifted; omega)
    simp only [shifted, mul_zero, add_zero, cell_right] at hx
    rw [hx]
    apply congrArg (cell _); omega
  · congr 1
    simp only [after, View.map, weight]
    symm
    apply value_of_cell (by omega) (by omega)
    rw [source_at a (d.val + 5*c.val + 25*b.val) 0]
    · simpa [digit] using map₃_at (digit (r.perm a)) (t a).w₃ b c d 0
        (by decide) (by intro i; unfold digit; omega)
    all_goals omega

theorem five_ok (ok : r.five t = true) (a b c d e : Letter) :
    r.Inequality t (.five a b c d e) (r.after t a (.four b c d e)) := by
  unfold five at ok
  have hm := pairMask_at 125 (e.val + 5*d.val + 25*c.val) 0 a b (by omega)
    (by decide) (by omega)
  simp only [mul_zero, add_zero] at hm
  have hb := batch_at (i := e.val + 5*d.val + 25*c.val + 125*b.val + 625*a.val)
    (h := d.val + 5*c.val + 25*b.val + 125*a.val) (.five a b c d e) ok (by decide) (by omega)
    (by rw [View.last]; omega) (by rw [hm, View.popCost]; split <;> simp)
  refine le_trans (le_of_eq ?_) hb
  congr 1
  · apply Finset.sum_congr rfl
    intro x _
    congr 1
    simp only [after, View.push, View.map, weight, Fin.val_zero, mul_zero, add_zero]
    symm
    apply value_of_cell (by omega) (by omega)
    exact push₅_at _ _ _ _ _ _ _ _
  · congr 1
    simp only [after, View.map, weight]
    symm
    apply value_of_cell (by omega) (by omega)
    rw [source_at a (e.val + 5*d.val + 25*c.val + 125*b.val) 0]
    · simpa [digit] using map₄_at (digit (r.perm a)) (t a).w₄ b c d e 0
        (by decide) (by intro i; unfold digit; omega) (by unfold digit; omega)
    all_goals omega

theorem many_ok (ok : r.many t = true) (h : Fin 7) (a b c z : Letter) :
    r.Inequality t (.many h a b c z)
      ((t a).bound h (r.perm a b) (r.perm a c) (r.perm a z)) := by
  unfold many at ok
  have hm := pairMask_at 25 (z.val + 5*c.val) h.val a b (by omega) (by omega) (by omega)
  have hb := batch_at (i := z.val + 5*c.val + 25*b.val + 125*a.val + 625*h.val)
    (h := c.val + 5*b.val + 25*a.val + 125*h.val) (.many h a b c z) ok (by decide) (by omega)
    (by rw [View.last]; omega) (by rw [hm, View.popCost]; split <;> simp)
  refine le_trans (le_of_eq ?_) hb
  congr 1
  · apply Finset.sum_congr rfl
    intro x _
    congr 1
    simp only [after, View.push, View.map, weight]
    symm
    apply value_of_cell (by omega) (by omega)
    exact pushLong_at _ _ _ _ _ _ _ _
  · congr 1
    unfold bound
    symm
    apply value_of_cell (by omega) (by omega)
    rw [source_at a (z.val + 5*c.val + 25*b.val) h.val]
    · have hx := map₃_at (digit (r.perm a)) (t a).upper b c z (5*h.val) (by omega)
        (by intro i; unfold digit; omega)
      simp only [digit] at hx
      convert hx using 2 <;> omega
    all_goals omega

end ShuffleSquare.Packed.Row
