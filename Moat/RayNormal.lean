module

public import Moat.Ray

/-! # Normal part of the first kinetic term after mixing arbitrary records
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Ray
open Moat.Spectral Moat.Dual Moat.Mirror
variable {L : ℕ} [NeZero L] {I J : Type} [Fintype I] [Nonempty I] [Fintype J]
    {r a b c d t s : ℝ} {ψ : Wave (Site L)} {f g h p q : Site L → ℝ}
    {T U : Mirror.Test I L}

variable {H : J → Site L → ℝ} {A : J → Mirror.Test I L}


def after (r : ℝ) (f : Site L → ℝ) (T : Mirror.Test I L) (ψ : Wave (Site L)) (x y : Site L) :=
  lower (freeMode I r (packet f y)) (T x (record I r ψ))

def cross (r : ℝ) (f : Site L → ℝ) (T U : Mirror.Test I L) (ψ : Wave (Site L)) (x y : Site L) :=
  ⟪after r f T ψ x y,after r f U ψ y x⟫_ℂ

theorem cross_sum (hr : 1 < r) (ht : ∀ x, idle r (T x)) (hu : ∀ x, idle r (U x))
    (hb : ∀ x w, ‖T x w‖ ≤ b * ‖w‖) (hc : ∀ x w, ‖U x w‖ ≤ b * ‖w‖)
    (f : Site L → ℝ) (ψ : Wave (Site L)) (z : Site L) :
    ∑ x, ‖cross r f T U ψ x (x-z)‖ ≤ b^2*Spectral.mass ψ f := by
  have h₁ : ∑ x, ‖after r f T ψ x (x-z)‖^2 ≤ b^2*Spectral.mass ψ f := by
    simp only [after,sub_eq_add_neg]
    exact position_one hr ht hb f (-z) ψ
  have h₂ : ∑ x, ‖after r f U ψ (x-z) x‖^2 ≤ b^2*Spectral.mass ψ f := by
    refine le_trans (le_of_eq ?_) (position_one hr hu hc f z ψ)
    refine Fintype.sum_equiv (Equiv.subRight z) _ _ fun x => ?_
    simp only [after,Equiv.subRight_apply,sub_add_cancel]
  have he : 2*∑ x, ‖cross r f T U ψ x (x-z)‖ ≤
      ∑ x, ‖after r f T ψ x (x-z)‖^2 + ∑ x, ‖after r f U ψ (x-z) x‖^2 := by
    rw [mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro x _
    rw [cross]
    linarith only [norm_inner_le_norm (𝕜:=ℂ) (after r f T ψ x (x-z)) (after r f U ψ (x-z) x),
      sq_nonneg (‖after r f T ψ x (x-z)‖ - ‖after r f U ψ (x-z) x‖)]
  linarith only [he,h₁,h₂]

def blend (r : ℝ) (H : J → Site L → ℝ) (A : J → Mirror.Test I L)
    (ψ : Wave (Site L)) (u x : Site L) :=
  ∑ i, (H i u : ℂ) • A i x (record I r ψ)

def input (r : ℝ) (H : J → Site L → ℝ) (A : J → Mirror.Test I L)
    (ψ : Wave (Site L)) (t k x : Site L) :=
  conj (plane k x) • blend r H A ψ (k+t) x

def extra (r : ℝ) (f : Site L → ℝ) (H : J → Site L → ℝ) (A : J → Mirror.Test I L)
    (ψ : Wave (Site L)) (t k : Site L) :=
  ∑ x, ∑ y, (⟪lower (freeMode I r (packet f y)) (input r H A ψ t k x),
     lower (freeMode I r (packet f x)) (input r H A ψ t k y)⟫_ℂ).re

omit [Nonempty I] in
theorem expand (r : ℝ) (f : Site L → ℝ) (H : J → Site L → ℝ) (A : J → Mirror.Test I L)
    (ψ : Wave (Site L)) (t k : Site L) :
    extra r f H A ψ t k =
      ∑ i, ∑ j, ∑ x, ∑ y, (H i (k+t)*H j (k+t)) *
        (plane k x * conj (plane k y) * cross r f (A i) (A j) ψ x y).re := by
  rw [extra]
  conv => rhs;rw [collect]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [input,blend,map_smul,map_sum,smul_sum]
  rw [sum_inner]
  simp only [inner_sum,inner_smul_left,inner_smul_right,starRingEnd_self_apply,Complex.conj_ofReal,Complex.re_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [←Complex.re_ofReal_mul,Complex.ofReal_mul,cross,after,after]
  congr 1
  ring

end Ray
end Moat
