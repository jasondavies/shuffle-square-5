module

public import ShuffleSquare.Automata.Language

@[expose] public section

/-!
# Finite support and coefficients of a weighted language

The restriction to words of bounded length lets us recover a language
from its coefficients. A left quotient reads a fixed prefix on the
automaton, retaining all remaining paths and their weights.
-/

namespace ShuffleSquare.Automata
open Generations Finset
noncomputable section

def Short (n : ℕ) (A : Lang) : Prop :=
  ∀ f g : Value, (∀ x : Word, x.length ≤ n → f x = g x) → A f = A g

def Positive (A : Lang) : Prop := ∀ f : Value, (∀ x, 0 ≤ f x) → 0 ≤ A f

variable {m n : ℕ} {A B : Lang}

theorem Short.mono (h : Short m A) (hm : m ≤ n) : Short n A :=
  fun f g hfg => h f g fun x hx => hfg x (hx.trans hm)

theorem Short.add (ha : Short n A) (hb : Short n B) : Short n (A+B) := by
  intro f g hfg
  rw [LinearMap.add_apply, LinearMap.add_apply, ha f g hfg, hb f g hfg]

theorem Short.scale (ha : Short n A) (s : ℚ) : Short n (s • A) := by
  intro f g hfg
  rw [LinearMap.smul_apply, LinearMap.smul_apply, ha f g hfg]

theorem Short.sum {α : Type} (s : Finset α) (f : α → Lang) (h : ∀ i ∈ s, Short n (f i)) :
    Short n (∑ i ∈ s, f i) := by
  intro u v huv
  rw [LinearMap.sum_apply, LinearMap.sum_apply]
  exact sum_congr rfl fun i hi => h i hi u v huv

theorem Positive.add (ha : Positive A) (hb : Positive B) : Positive (A+B) :=
  fun f hf => add_nonneg (ha f hf) (hb f hf)

theorem Positive.scale (ha : Positive A) {s : ℚ} (hs : 0 ≤ s) : Positive (s • A) :=
  fun f hf => mul_nonneg hs (ha f hf)

theorem Positive.step (ha : Positive A) (a : Letter) : Positive (step a A) := by
  intro f hf
  apply ha (read a f)
  intro x
  cases x with
  | nil => exact le_rfl
  | cons b t => rw [read]; split <;> first | apply hf | exact le_rfl

theorem Positive.finish (ha : Positive A) (u : Word) : Positive (finish u A) := by
  induction u generalizing A with
  | nil => exact fun _ _ => le_rfl
  | cons a u ih =>
    cases u with
    | nil =>
      intro f hf
      exact mul_nonneg (ha (test [a]) (by intro x; unfold test; split <;> simp)) (hf [])
    | cons b t =>
      rw [finish_cons]
      exact Positive.add (fun f hf => ih ha (fun y => f (a::y)) (fun y => hf _))
        (ih (ha.step a))

theorem short_finish (u : Word) (A : Lang) : Short u.length (finish u A) := by
  induction u generalizing A with
  | nil => exact fun _ _ _ => rfl
  | cons a u ih =>
    cases u with
    | nil =>
      intro f g h
      rw [finish_one, LinearMap.smul_apply, LinearMap.smul_apply, single_apply, single_apply,
        h [] (Nat.zero_le _)]
    | cons b t =>
      rw [finish_cons]
      refine Short.add ?_ ((ih (step a A)).mono (by simp))
      intro f g h
      rw [emit_apply, emit_apply]
      exact ih A _ _ fun y hy => h (a::y) (Nat.succ_le_succ hy)

theorem Short.replace (ha : Short n A) : Short n (replaceAll A) := by
  intro f g hfg
  rw [replaceAll_apply, replaceAll_apply]
  apply ha
  intro x hx
  unfold reset
  exact congrArg (· / (5 : ℚ)^x.length)
    (sum_congr rfl fun i _ => hfg _ (by simpa using hx))

def words (n : ℕ) : Finset Word :=
  (range (n+1)).biUnion fun i => univ.image (@List.ofFn Letter i)

@[simp] theorem mem_words (x : Word) : x ∈ words n ↔ x.length ≤ n := by
  constructor
  · intro h
    obtain ⟨i, hi, h⟩ := mem_biUnion.mp h
    obtain ⟨f, _, rfl⟩ := mem_image.mp h
    simpa using Nat.le_of_lt_succ (mem_range.mp hi)
  · intro h
    exact mem_biUnion.mpr ⟨x.length, mem_range.mpr (Nat.lt_succ_of_le h),
      mem_image.mpr ⟨x.get, mem_univ _, List.ofFn_get _⟩⟩

theorem Short.expand (ha : Short n A) (f : Value) :
    A f = ∑ x ∈ words n, f x * A (test x) := by
  have h : A f = A (∑ x ∈ words n, f x • test x) := by
    refine ha _ _ fun y hy => ?_
    change _ = single y (∑ x ∈ words n, f x • test x)
    rw [map_sum]
    simp [map_smul, test, hy]
  rw [h, map_sum]
  simp only [map_smul, smul_eq_mul]

theorem Short.ext (ha : Short n A) (hb : Short n B)
    (h : ∀ x, A (test x) = B (test x)) : A = B := by
  refine LinearMap.ext fun f => ?_
  rw [ha.expand f, hb.expand f]
  simp only [h]

/-- All paths left after reading the given prefix. -/
def walk : Word → Lang → Lang
  | [], A => A
  | a::u, A => walk u (step a A)

theorem walk_snoc (x : Word) (a : Letter) (A : Lang) :
    walk (x ++ [a]) A = step a (walk x A) := by
  induction x generalizing A with
  | nil => rfl
  | cons b t ih => simp only [List.cons_append, walk, ih]

theorem walk_test (x z : Word) (A : Lang) :
    walk x A (test z) = A (test (x ++ z)) := by
  induction x generalizing A with
  | nil => rfl
  | cons a x ih =>
    rw [walk, ih, step_apply, List.cons_append]
    congr 1
    funext y
    cases y with
    | nil => simp [read, test]
    | cons b t =>
      by_cases h : a = b <;> simp [read, test, h, eq_comm]

theorem Positive.walk (ha : Positive A) (x : Word) : Positive (walk x A) := by
  induction x generalizing A with
  | nil => exact ha
  | cons a x ih => exact ih (ha.step a)

theorem Short.step (ha : Short n A) (a : Letter) : Short n (step a A) := by
  intro f g hfg
  rw [step_apply, step_apply]
  apply ha
  intro x hx
  cases x with
  | nil => rfl
  | cons b t =>
    simp only [read, hfg t (by simp at hx; omega)]

theorem Short.walk (ha : Short n A) (x : Word) : Short n (walk x A) := by
  induction x generalizing A with
  | nil => exact ha
  | cons a x ih => exact ih (ha.step a)

theorem Short.too_long (ha : Short n A) {x : Word} (hx : n < x.length) :
    Automata.walk x A = 0 := by
  refine (ha.walk x).ext (fun _ _ _ => rfl) fun z => ?_
  rw [walk_test, LinearMap.zero_apply, ← map_zero A]
  refine ha _ _ fun y hy => ?_
  have h : y ≠ x ++ z := by
    intro he
    rw [he, List.length_append] at hy
    omega
  simp [test, h]

end
end ShuffleSquare.Automata
