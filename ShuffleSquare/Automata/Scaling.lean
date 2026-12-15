module

public import ShuffleSquare.Automata.Size

@[expose] public section

/-!
# Integer scaling of the row recurrence

The unscaled rows omit the factor 1/K. Multiplication by D^t at cut t
makes each ordinary step a multiplication by B. The factor of five in B
is enough to divide exactly at any replacement.
-/

namespace ShuffleSquare.Automata
open Generations Finset
noncomputable section

def D : ℚ := 5 * 3535
def B : ℚ := 5 * 3537

theorem D_beta : D * beta = B := by norm_num [D, B, beta]

def Whole (r : ℚ) := ∃ k : ℕ, r = k

theorem whole_zero : Whole 0 := ⟨0, by simp⟩
theorem whole_one : Whole 1 := ⟨1, by simp⟩
theorem whole_D : Whole D := ⟨17675, by norm_num [D]⟩
theorem whole_B : Whole B := ⟨17685, by norm_num [B]⟩

variable {r s : ℚ} {A : Lang} {n m : ℕ}

theorem Whole.add (h : Whole r) (k : Whole s) : Whole (r+s) := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := k
  exact ⟨a+b, by simp⟩

theorem Whole.mul (h : Whole r) (k : Whole s) : Whole (r*s) := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := k
  exact ⟨a*b, by simp⟩

theorem Whole.pow (h : Whole r) (n : ℕ) : Whole (r^n) := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨a^n, by simp⟩

theorem whole_sum {α : Type} (t : Finset α) (f : α → ℚ)
    (h : ∀ x ∈ t, Whole (f x)) : Whole (∑ x ∈ t, f x) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [sum_empty]; exact whole_zero
  | @insert a t ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun x hx => h x (mem_insert_of_mem hx))

def Integral (A : Lang) := ∀ f : Value, (∀ x, Whole (f x)) → Whole (A f)

theorem Integral.bounded (h : Integral A) (hs : Short n A) (f : Value)
    (hf : ∀ x : Word, x.length ≤ n → Whole (f x)) : Whole (A f) := by
  rw [hs.expand f]
  refine whole_sum _ _ fun x hx => (hf x ((mem_words _).mp hx)).mul (h _ fun y => ?_)
  unfold test
  split
  · exact whole_one
  · exact whole_zero

theorem Integral.step (h : Integral A) (a : Letter) : Integral (step a A) := by
  intro f hf
  apply h (read a f)
  intro x
  cases x with
  | nil => exact whole_zero
  | cons b t =>
    rw [read]
    split
    · exact hf _
    · exact whole_zero

theorem Integral.finish (h : Integral A) (u : Word) : Integral (finish u A) := by
  induction u generalizing A with
  | nil => exact fun _ _ => whole_zero
  | cons a u ih =>
    cases u with
    | nil =>
      intro f hf
      rw [finish_one, LinearMap.smul_apply, single_apply, smul_eq_mul]
      refine (h _ (fun x => ?_)).mul (hf [])
      unfold test
      split
      · exact whole_one
      · exact whole_zero
    | cons b t =>
      intro f hf
      rw [finish_cons, LinearMap.add_apply, emit_apply]
      exact (ih h _ (fun _ => hf _)).add (ih (h.step a) _ hf)

theorem whole_reset (q : Word) (hm : q.length ≤ m) (f : Value) (hf : ∀ x, Whole (f x)) :
    Whole (B^m * reset q f) := by
  have h5 : (5 : ℚ)^m = 5^(m-q.length) * 5^q.length := by
    rw [← pow_add, Nat.sub_add_cancel hm]
  rw [reset, B, mul_pow, h5]
  have he := whole_sum (bucket q) (fun i => f (List.ofFn i)) (fun i _ => hf _)
  rw [mul_right_comm _ ((5 : ℚ)^q.length), mul_assoc,
    mul_div_cancel₀ _ (by positivity : (5 : ℚ)^q.length ≠ 0)]
  exact (((show Whole 5 from ⟨5, by norm_num⟩).pow _).mul
    ((show Whole 3537 from ⟨3537, by norm_num⟩).pow _)).mul he

theorem whole_transfer (w : Word) (j t : ℕ) (hj : j ≤ t)
    (h : Integral (D^j • A)) (f : Value)
    (hf : ∀ x : Word, x.length ≤ t-j → Whole (B^(t-j) * f x)) :
    Whole (D^t * transfer w j t A f) := by
  have he : D^t * beta^(t-j) = B^(t-j) * D^j := by
    rw [← D_beta, mul_pow, mul_right_comm, ← pow_add, Nat.sub_add_cancel hj]
  rw [transfer, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc, he, mul_assoc,
    ← smul_eq_mul (D^j), ← LinearMap.smul_apply, ← map_smul,
    ← smul_eq_mul, ← map_smul]
  refine (h.finish _).bounded (short_finish _ _) _ (fun x hx => hf x ?_)
  rw [block, List.length_take] at hx
  omega

theorem integer_row (w : Word) (t : ℕ) (c : Phase) : Integral (D^t • row w t c) := by
  induction t using Nat.strong_induction_on generalizing c with
  | ind t ih =>
    intro f hf
    have hs : Whole (fresh w t f) := by
      cases t with
      | zero => exact whole_zero
      | succ i => exact hf _
    rw [row_eq, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul, mul_add]
    refine ((whole_D.pow _).mul hs).add ?_
    rw [incoming, map_sum, LinearMap.sum_apply, mul_sum]
    refine whole_sum _ _ fun j hj => ?_
    have hj' := mem_range.mp hj
    have ht := ih j hj' (turn.symm c)
    rw [promote]
    split
    · rw [replaceAll_apply]
      exact whole_transfer w j t hj'.le ht _ (fun x hx => whole_reset x hx f hf)
    · exact whole_transfer w j t hj'.le ht f (fun x _ => (whole_B.pow _).mul (hf _))

end
end ShuffleSquare.Automata
