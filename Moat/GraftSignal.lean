module

public import Moat.GraftAmplitude
public import Moat.ClusterBound

/-! # Kinetic and contact identities for a pair plus a symmetric trimer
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


def signal (V : Pair X) (T : Triple X) := pair V + triple T
def rate (f : X → ℂ) (U : Pair X) := weight f + square U/2

variable {V : Pair X} {T : Triple X}

theorem signal_vac (V : Pair X) (T : Triple X) : signal V T 0 = 0 := by
  rw [signal,Finsupp.add_apply,fixed_novac (pair_fixed V) (by decide),
    fixed_novac (triple_fixed T) (by decide),add_zero]

theorem signal_cap (V : Pair X) (T : Triple X) : Cap 4 (signal V T) :=
  ((cap_fixed (pair_fixed V)).mono (by decide)).add
    ((cap_fixed (triple_fixed T)).mono (by decide))

theorem signal_norm (h : Sym V) (k : Sym3 T) : ‖signal V T‖^2 = square V/2 + cube T/6 := by
  rw [signal,fixed_norm (pair_fixed _) (triple_fixed _) (by decide),pair_norm h,triple_norm k]

theorem differ (h : Sym V) (k : Sym3 T) (x : X) :
    ann x (signal V T) = singleMap (V x) + pair (T x) := by
  rw [signal,map_add,pair_ann h,triple_ann k]

theorem split (f : X → ℂ) (h : Sym V) :
    ‖singleMap f + pair V‖^2 = rate f V := by
  have hf : Fixed 1 (singleMap f) := single_fixed _
  rw [fixed_norm hf (pair_fixed _) (by decide),singleMap_norm,pair_norm h,rate]

theorem one_leg (h : Sym V) (k : Sym3 T) (x : X) :
    ‖ann x (signal V T)‖^2 = rate (V x) (T x) := by
  rw [differ h k,split _ (k.1 x)]

theorem diagonal (h : Sym V) (k : Sym3 T) (x : X) (z : ℂ) (hz : V x x = -z^2) :
    source (signal V T) z x = singleMap (T x x + (2*z) • V x) +
      pair ((2*z) • T x) := by
  rw [source,differ h k,map_add,singleMap_ann,pair_ann (k.1 x),hz,
    map_add,map_smul,map_smul,smul_add,neg_smul]
  abel

theorem diagonal_norm (h : Sym V) (k : Sym3 T) (x : X) (z : ℂ) (hz : V x x = -z^2) :
    ‖source (signal V T) z x‖^2 =
      weight (T x x + (2*z) • V x) + 2*‖z‖^2 * square (T x) := by
  rw [diagonal h k x z hz,map_smul]
  have hf (v : X → ℂ) : Fixed 1 (singleMap v) := single_fixed _
  rw [fixed_norm (hf _) (fixed_smul (pair_fixed _) _) (by decide),
    singleMap_norm,norm_smul,mul_pow,pair_norm (k.1 x),norm_mul]
  norm_num
  ring

section Box
variable {V : Pair (Site L)} {T : Triple (Site L)}

omit [NeZero L] in
theorem sym_stencil (h : ∀ i, Sym (T i)) (x : Site L) : Sym (stencil T x) := by
  intro a b
  exact HC.stencil_symmetric h x a b

theorem one_stencil (h : Sym V) (k : Sym3 T) (x : Site L) :
    ‖ga x (signal V T)‖^2 = rate (stencil V x) (stencil T x) := by
  simp only [ga_apply,differ h k,HC.stencil_add,HC.stencil_map]
  exact split _ (sym_stencil k.1 x)

theorem two_stencil (h : Sym V) (k : Sym3 T) (x : Site L) :
    ‖ga2 x (signal V T)‖^2 = rate (stencil (stencil V) x) (stencil (stencil T) x) := by
  rw [ga2_apply,show (fun i => ga i (signal V T)) =
      fun i => singleMap (stencil V i) + pair (stencil T i) by
    funext i
    simp only [ga_apply,differ h k,HC.stencil_add,HC.stencil_map]]
  rw [HC.stencil_add,HC.stencil_map,HC.stencil_map]
  exact split _ (sym_stencil (sym_stencil k.1) x)

end Box
end Graft
end Moat
