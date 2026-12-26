module

public import Moat.GraftGrade

/-! # Symmetric two- and three-particle amplitudes and their exact norms
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Graft
open Moat.Bath
variable {X Y : Type} [Fintype X] [Fintype Y] {d e j L : ℕ} [NeZero L]
    {u v w : Wave X} {x y : X} {a b c t : ℝ}


abbrev Pair (X : Type) := X → X → ℂ
abbrev Triple (X : Type) := X → Pair X

def Sym (V : Pair X) : Prop := ∀ i j, V i j = V j i
def Sym3 (T : Triple X) : Prop := (∀ i, Sym (T i)) ∧ (∀ i j, T i j = T j i)

def singleMap : (X → ℂ) →ₗ[ℂ] Wave X where
  toFun := single
  map_add' f g := by simp only [single,grade,Pi.add_apply,add_smul,map_add,sum_add_distrib,smul_add]
  map_smul' a f := by
    simp only [single,grade,Pi.smul_apply,smul_eq_mul,←smul_smul,map_smul,←smul_sum,
      RingHom.id_apply]
    module

def pair : Pair X →ₗ[ℂ] Wave X where
  toFun V := grade 1 fun i => singleMap (V i)
  map_add' f g := by simp only [grade,Pi.add_apply,map_add,sum_add_distrib,smul_add]
  map_smul' a f := by
    simp only [grade,Pi.smul_apply,map_smul,←smul_sum,RingHom.id_apply]
    module

def triple : Triple X →ₗ[ℂ] Wave X where
  toFun T := grade 2 fun i => pair (T i)
  map_add' f g := by simp only [grade,Pi.add_apply,map_add,sum_add_distrib,smul_add]
  map_smul' a f := by
    simp only [grade,Pi.smul_apply,map_smul,←smul_sum,RingHom.id_apply]
    module

variable {V : Pair X} {T : Triple X}

theorem pair_fixed (V : Pair X) : Fixed 2 (pair V) :=
  grade_fixed fun _ => single_fixed _

theorem triple_fixed (T : Triple X) : Fixed 3 (triple T) :=
  grade_fixed fun _ => pair_fixed _

theorem singleMap_ann (f : X → ℂ) (x : X) :
    ann x (singleMap f) = f x • omega X := single_ann f x

theorem singleMap_norm (f : X → ℂ) : ‖singleMap f‖^2 = weight f := single_norm f

theorem pair_ann (h : Sym V) (x : X) :
    ann x (pair V) = singleMap (V x) := by
  refine grade_ann (f:=fun i => singleMap (V i)) (d:=1)
    (fun _ => single_fixed _) (fun i j => ?_) x
  rw [singleMap_ann,singleMap_ann,h i j]

theorem triple_ann (h : Sym3 T) (x : X) : ann x (triple T) = pair (T x) := by
  refine grade_ann (f:=fun i => pair (T i)) (d:=2)
    (fun _ => pair_fixed _) (fun i j => ?_) x
  rw [pair_ann (h.1 j),pair_ann (h.1 i),h.2 i j]

def square (V : Pair X) := ∑ i, weight (V i)
def cube (T : Triple X) := ∑ i, square (T i)

theorem pair_norm (h : Sym V) : ‖pair V‖^2 = square V/2 := by
  have he := (pair_fixed V).mass
  simp only [pair_ann h,singleMap_norm,Nat.cast_ofNat] at he
  unfold square
  linarith only [he]

theorem triple_norm (h : Sym3 T) : ‖triple T‖^2 = cube T/6 := by
  have he := (triple_fixed T).mass
  simp only [triple_ann h,fun i => pair_norm (h.1 i),←sum_div,Nat.cast_ofNat] at he
  unfold cube
  linarith only [he]

end Graft
end Moat
