module

public import ShuffleSquare.Generations.Growth
public import Mathlib.Algebra.Module.Submodule.LinearMap
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.BigOperators.Module

@[expose] public section

/-!
# Weighted languages and a complete generation

A vertex is described by its action on a terminal payoff function. This is
linear, with coefficients given by the masses of individual words. The
graph construction will only use languages supported in bounded length.
-/

namespace ShuffleSquare.Automata
open Generations Finset
noncomputable section

abbrev Value := Word → ℚ
abbrev Lang := Value →ₗ[ℚ] ℚ

def single (x : Word) : Lang where
  toFun f := f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem single_apply (x : Word) (f : Value) : single x f = f x := rfl

def test (x : Word) : Value := fun y => if y = x then 1 else 0

/-- Only words starting with a contribute. Remove their first letter. -/
def read (a : Letter) (f : Value) : Value
  | [] => 0
  | b::t => if a = b then f t else 0

def shift (a : Letter) : Value →ₗ[ℚ] Value where
  toFun := read a
  map_add' f g := by
    funext x
    cases x with
    | nil => simp [read]
    | cons b t => by_cases h : a = b <;> simp [read, h]
  map_smul' s f := by
    funext x
    cases x with
    | nil => simp [read]
    | cons b t => by_cases h : a = b <;> simp [read, h]

def liftPayoff (F : Value →ₗ[ℚ] Value) : Lang →ₗ[ℚ] Lang where
  toFun A := A.comp F
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The weighted sum of all destinations under edges labelled a. -/
def step (a : Letter) : Lang →ₗ[ℚ] Lang := liftPayoff (shift a)

@[simp] theorem step_apply (a : Letter) (A : Lang) (f : Value) :
    step a A f = A (read a f) := rfl

def emit (a : Letter) : Lang →ₗ[ℚ] Lang := liftPayoff {
  toFun := fun f t => f (a::t)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl }

@[simp] theorem emit_apply (a : Letter) (A : Lang) (f : Value) :
    emit a A f = A (fun y => f (a::y)) := rfl

def lastPop (a : Letter) : Lang →ₗ[ℚ] Lang where
  toFun A := A (test [a]) • single []
  map_add' A B := by rw [LinearMap.add_apply, add_smul]
  map_smul' s A := by rw [LinearMap.smul_apply, RingHom.id_apply, smul_assoc]

/-- Distribution of the next generation. The block must end with a pop.
The factor beta to the length of the block is applied separately. -/
def finish : Word → Lang →ₗ[ℚ] Lang
  | [] => 0
  | [a] => lastPop a
  | a::b::t => (emit a).comp (finish (b::t)) + (finish (b::t)).comp (step a)

theorem finish_one (a : Letter) (A : Lang) :
    finish [a] A = A (test [a]) • single [] := rfl

theorem finish_cons (a b : Letter) (t : Word) (A : Lang) :
    finish (a::b::t) A = emit a (finish (b::t) A) + finish (b::t) (step a A) := rfl

/-- Redistribute all masses uniformly within their profiles, with divisor
5^length as in the proof of the safety lemma. -/
def replacePayoff : Value →ₗ[ℚ] Value where
  toFun f q := reset q f
  map_add' f g := by funext q; simp [reset, sum_add_distrib, add_div]
  map_smul' s f := by
    funext q
    simp [reset, ← mul_sum, mul_div_assoc]

def replaceAll : Lang →ₗ[ℚ] Lang := liftPayoff replacePayoff

@[simp] theorem replaceAll_apply (A : Lang) (f : Value) :
    replaceAll A f = A (fun q => reset q f) := rfl

end
end ShuffleSquare.Automata
