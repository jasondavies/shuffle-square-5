module

public import ShuffleSquare.Packed.Geometry
public import ShuffleSquare.View
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# One batch of inequalities

Each push costs 50, with another 50 if the pushed letter differs from the
last. A pop costs 400, with another 400 if the first two letters agree.
Two masks specify exactly where these surcharges apply.
-/

namespace ShuffleSquare.Packed

def lastDiff (a : Letter) := (scale 6250 - 1) ^^^ mask 1 a

def pairMask (s : ℕ) :=
  let pair := fun a => mask (5*s) a &&& mask s a
  pair 0 ||| pair 1 ||| pair 2 ||| pair 3 ||| pair 4

theorem pairMask_at (s l h : ℕ) (a b : Letter)
    (hl : l < s) (hh : h < 6250 / (5*(5*s))) (hb : a.val + 5*h < 6250 / (5*s)) :
    cell (pairMask s) (l + s*b.val + 5*s*a.val + 5*(5*s)*h) =
      if a = b then B-1 else 0 := by
  have ha (x : Letter) :
      cell (mask (5*s) x) (l + s*b.val + 5*s*a.val + 5*(5*s)*h) =
        if a = x then B-1 else 0 := by
    apply cell_mask_at _ _ _ _ _ _ hh
    have he := Nat.mul_le_mul_left s b.isLt
    rw [Nat.mul_succ, Nat.mul_comm s 5] at he
    omega
  have hb' (x : Letter) :
      cell (mask s x) (l + s*b.val + 5*s*a.val + 5*(5*s)*h) =
        if b = x then B-1 else 0 := by
    rw [show l + s*b.val + 5*s*a.val + 5*(5*s)*h =
          l + s*b.val + 5*s*(a.val + 5*h) by ring]
    exact cell_mask_at _ _ _ _ _ hl hb
  simp only [pairMask, cell_or, cell_and, ha, hb']
  fin_cases a <;> fin_cases b <;> decide

def plusFive (p : Letter → ℕ) := p 0 + p 1 + p 2 + p 3 + p 4

theorem plusFive_eq (p : Letter → ℕ) : plusFive p = ∑ a, p a := by
  simp [plusFive, Fin.sum_univ_succ, add_assoc]

def pushes (p : Letter → ℕ) :=
  50 * plusFive (fun a => trim (p a) + (trim (p a) &&& lastDiff a))

def pop (q m : ℕ) := 400 * (trim q + (trim q &&& m))

def batch (n w : ℕ) (p : Letter → ℕ) (q m : ℕ) :=
  fits n (pushes p + pop q m) (707 * trim w)

private def cost (p : Letter → ℕ) (a : Letter) (i : ℕ) :=
  value (p a) i + (value (p a) i &&& cell (lastDiff a) i)

private theorem pushes_vec (p : Letter → ℕ) :
    Vector (pushes p) (500*(2^32-1))
      (fun i => 50 * plusFive (fun a => cost p a i)) := by
  let v := fun a => (trimmed (p a)).add ((trimmed (p a)).mask (lastDiff a))
  exact (((((v 0).add (v 1)).add (v 2)).add (v 3)).add (v 4)).mul 50

private theorem pop_vec (q m : ℕ) :
    Vector (pop q m) (800*(2^32-1))
      (fun i => 400 * (value q i + (value q i &&& cell m i))) :=
  ((trimmed q).add ((trimmed q).mask m)).mul 400

private theorem push_cost_at {i h : ℕ} {d : View} (hi : i < 6250)
    (hlast : i = d.last.val + 5*h) (p : Letter → ℕ) (a : Letter) :
    50 * cost p a i = d.pushCost a * value (p a) i := by
  have hm : cell (mask 1 a) i = if d.last = a then B-1 else 0 := by
    rw [show i = 0 + 1*d.last.val + 5*1*h by omega]
    exact cell_mask_at _ _ _ _ _ (by decide) (by omega)
  rw [cost, lastDiff, cell_xor, cell_full hi, hm, View.pushCost]
  by_cases he : a = d.last
  · subst a
    simp
  · rw [ite_eq_right (Ne.symm he), ite_eq_right he, Nat.xor_zero, value, cell_mask]
    ring

theorem batch_at {n w q m i h : ℕ} {p : Letter → ℕ} (d : View)
    (ok : batch n w p q m = true) (hn : n ≤ 6250) (hi : i < n)
    (hlast : i = d.last.val + 5*h)
    (hpop : (d.popCost = 400 ∧ cell m i = 0) ∨ (d.popCost = 800 ∧ cell m i = B-1)) :
    (∑ a, d.pushCost a * value (p a) i) + d.popCost * value q i ≤ 707 * value w i := by
  have hu := hi.trans_le hn
  have hs := fits_le ((pushes_vec p).add (pop_vec q m)) (by decide) ok hn hi
  rw [((trimmed w).mul 707 (by decide) i hu).1, plusFive_eq, Finset.mul_sum] at hs
  simp_rw [push_cost_at hu hlast] at hs
  rcases hpop with ⟨hc, hm⟩ | ⟨hc, hm⟩
  · rw [hm, Nat.and_zero, add_zero] at hs
    rw [hc]
    exact hs
  · rw [hm, show value q i &&& (B-1) = value q i from cell_mask _ _] at hs
    rw [hc]
    linarith

/-- Comparison of a layer of weights with proposed upper bounds after a pop. -/
def covers (n x y : ℕ) := fits n (trim x) (trim y)

theorem covers_at {n x y i : ℕ} (ok : covers n x y = true) (hn : n ≤ 6250) (hi : i < n) :
    value x i ≤ value y i :=
  fits_le (trimmed x) (by decide) ok hn hi

end ShuffleSquare.Packed
