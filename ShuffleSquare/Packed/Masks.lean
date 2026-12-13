module

public import ShuffleSquare.Packed.Arithmetic

@[expose] public section

/-!
# Masks and componentwise comparison

Repeated blocks implement the masks. To check a comparison we recover the
proposed nonnegative differences by subtraction, retain only 43 bits per
difference, and check an addition. Thus even a borrow across a digit boundary
in the subtraction cannot cause false acceptance.
-/

namespace ShuffleSquare.Packed

private def ones (r n : ℕ) := (r ^ n - 1)/(r - 1)

private theorem ones_succ (r : ℕ) (hr : 1 < r) (n : ℕ) :
    ones r (n+1) = 1 + r * ones r n := by
  have hm (j : ℕ) (hj : (r-1) * ones r j = r ^ j - 1) :
      r ^ (j+1) - 1 = (r-1) * (1 + r * ones r j) := by
    have he : (r-1) * (1 + r * ones r j) = r-1 + r * ((r-1) * ones r j) := by ring
    have hl : r ≤ r * r ^ j := Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
    rw [he, hj, Nat.mul_sub_left_distrib, mul_one, pow_succ']
    omega
  have aux (j : ℕ) : (r-1) * ones r j = r ^ j - 1 := by
    induction j with
    | zero => simp [ones]
    | succ j ih =>
      unfold ones
      rw [hm j ih, Nat.mul_div_cancel_left _ (by omega : 0 < r-1)]
  exact Nat.div_eq_of_eq_mul_right (by omega) (hm n (aux n))

/-- Concatenate `n` copies of a block of `s` digits each. -/
def copies (s n x : ℕ) := ((scale (s*n) - 1) / (scale s - 1)) * x

private theorem copies_succ (s n x : ℕ) (hs : 0 < s) :
    copies s (n+1) x = x + B^s * copies s n x := by
  have hr : 1 < B^s := Nat.one_lt_pow (by omega) (by decide)
  simp only [copies, scale_eq, Nat.pow_mul]
  change ones (B^s) (n+1) * x = x + B^s * (ones (B^s) n * x)
  rw [ones_succ _ hr, add_mul, one_mul, mul_assoc]

theorem cell_copies (s n x i t : ℕ) (hi : i < s) (ht : t < n) (hx : x < B^s) :
    cell (copies s n x) (i + s*t) = cell x i := by
  induction t generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [mul_zero, add_zero, ← cell_low s _ i hi, low_eq, copies_succ s n x (by omega),
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  | succ t ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Nat.mul_succ, ← add_assoc, ← cell_right, right_eq, copies_succ s n x (by omega),
        Nat.add_mul_div_left _ _ (pow_pos B_pos _), Nat.div_eq_of_lt hx, zero_add]
      exact ih n (by omega)

theorem cell_full {n i : ℕ} (hi : i < n) : cell (scale n - 1) i = B - 1 := by
  have h := cell_low n (left (B-1) i) i hi
  rw [low, cell_and, cell_left _ _ _ le_rfl, Nat.sub_self] at h
  have h0 : cell (B-1) 0 = B-1 := by decide
  rw [h0, Nat.and_comm, cell_mask] at h
  exact h

theorem cell_zero {x i : ℕ} (hx : x < B^i) : cell x i = 0 := by
  rw [cell_eq, Nat.div_eq_of_lt hx, Nat.zero_mod]

theorem cell_left_zero (x s i : ℕ) (hi : i < s) : cell (left x s) i = 0 := by
  rw [cell_eq, left_eq, ← Nat.mod_mul_right_div_self, ← pow_succ]
  have h : B ^ (i+1) ∣ x * B ^ s :=
    dvd_mul_of_dvd_right (Nat.pow_dvd_pow B hi) _
  rw [Nat.mod_eq_zero_of_dvd h, Nat.zero_div]

/-- Select digit positions with base-five digit `a` at place value `s`.
The strides used are 1, 5, 25, 125 and 625. -/
def mask (s : ℕ) (a : Fin 5) :=
  copies (5*s) (6250 / (5*s)) (left (scale s - 1) (s*a.val))

private theorem pos_lt {s l : ℕ} (hl : l < s) {i j : ℕ} (hij : i < j) :
    l + s*i < s*j := by
  have h := Nat.mul_le_mul_left s hij
  rw [Nat.mul_succ] at h
  omega

theorem cell_mask_at (s l h : ℕ) (a b : Fin 5)
    (hl : l < s) (hh : h < 6250 / (5*s)) :
    cell (mask s b) (l + s*a.val + 5*s*h) = if a = b then B-1 else 0 := by
  have hb : s + s*b.val ≤ 5*s := by
    have he := Nat.mul_le_mul_left s b.isLt
    rw [Nat.mul_succ, Nat.mul_comm s 5] at he
    omega
  have hs : left (scale s - 1) (s*b.val) < B ^ (5*s) := by
    rw [left_eq, scale_eq]
    refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right B_pos hb)
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (pow_pos B_pos _) (by decide)) (pow_pos B_pos _)
  rw [mask, cell_copies _ _ _ _ _ (by rw [Nat.mul_comm 5]; exact pos_lt hl a.isLt) hh hs]
  by_cases he : a = b
  · subst b
    rw [ite_eq_left rfl, cell_left _ _ _ (by omega), Nat.add_sub_cancel]
    exact cell_full hl
  · rw [ite_eq_right he]
    rcases lt_or_gt_of_ne (show a.val ≠ b.val from fun e => he (Fin.ext e)) with hlt | hgt
    · exact cell_left_zero _ _ _ (pos_lt hl hlt)
    · have hc := Nat.mul_le_mul_left s hgt
      rw [Nat.mul_succ] at hc
      rw [cell_left _ _ _ (by omega)]
      apply cell_zero
      rw [scale_eq]
      exact (Nat.sub_lt (pow_pos B_pos _) (by decide)).trans_le
        (Nat.pow_le_pow_right B_pos (by omega))

def trim (x : ℕ) := x &&& copies 1 6250 (2^32-1)

def value (x i : ℕ) := cell (trim x) i

private theorem cell_uniform {i k : ℕ} (hi : i < 6250) (hk : k < B) :
    cell (copies 1 6250 k) i = k := by
  have hc := cell_copies 1 6250 k 0 i (by decide) hi (by simpa using hk)
  simpa [cell_eq, Nat.mod_eq_of_lt hk] using hc

theorem value_eq {i : ℕ} (x : ℕ) (hi : i < 6250) :
    value x i = cell x i &&& (2^32-1) := by
  rw [value, trim, cell_and, cell_uniform hi (by decide)]

theorem trimmed (x : ℕ) : Vector (trim x) (2^32-1) (value x) := by
  intro i hi
  refine ⟨rfl, ?_⟩
  rw [value_eq _ hi]
  exact Nat.and_le_right

def difference (n x y : ℕ) :=
  (low n y - low n x) &&& copies 1 6250 (2^43-1)

def fits (n x y : ℕ) := decide (low n (x + difference n x y) = low n y)

theorem fits_le {n x y m : ℕ} {f : ℕ → ℕ} (hx : Vector x m f)
    (hm : m + (2^43-1) < B) (ok : fits n x y = true) (hn : n ≤ 6250)
    {i : ℕ} (hi : i < n) : f i ≤ cell y i := by
  have hd : Vector (difference n x y) (2^43-1) (cell (difference n x y)) := by
    intro j hj
    refine ⟨rfl, ?_⟩
    rw [difference, cell_and, cell_uniform hj (by decide)]
    exact Nat.and_le_right
  have he := congrArg (fun z => cell z i) (of_decide_eq_true ok)
  rw [cell_low _ _ _ hi, cell_low _ _ _ hi, ((hx.add hd hm) i (hi.trans_le hn)).1] at he
  exact (Nat.le_add_right _ _).trans_eq he

end ShuffleSquare.Packed
