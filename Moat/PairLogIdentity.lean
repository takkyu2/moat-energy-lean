module

public import Moat.PairLogKinetic

/-! # Redistributing three annihilations exactly between the kinetic legs
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace PairLog

open Moat.Atlas Moat.Chords Moat.Shear
variable {L : ℕ} [NeZero L] {k l q P : Site L}
  {r t w u a b e δ s₀ T B D A d α η : ℝ}
local notation "𝑉" => volume L


variable {v m n : Site L} {σ b₀ : ℝ}

variable {E : Type*} [NormedAddCommGroup E] {U : Site L → Site L → E}
    {F : Site L → Site L → Site L → E}

variable [InnerProductSpace ℂ E]

def pairing (F G : Site L → Site L → Site L → E) :=
  total fun k l v => (⟪F k l v,G k l v⟫_ℂ).re

variable {G : Site L → Site L → Site L → E}

theorem cycle_pair (hG : ∀ k l v, G l v k = G k l v)
    (F : Site L → Site L → Site L → E) :
    pairing (triple F) G = 3*pairing F G := by
  have ha := rotate_three (fun k l v => (⟪F k l v,G k l v⟫_ℂ).re)
  have hb := rotate_three (fun k l v => (⟪F l v k,G k l v⟫_ℂ).re)
  simp only [total] at ha hb
  simp_rw [show ∀ k l v, (⟪F l v k,G l v k⟫_ℂ).re = (⟪F l v k,G k l v⟫_ℂ).re by
    intro k l v; rw [hG k l v]] at ha
  simp_rw [show ∀ k l v, (⟪F v k l,G l v k⟫_ℂ).re = (⟪F v k l,G k l v⟫_ℂ).re by
    intro k l v; rw [hG k l v]] at hb
  simp only [pairing,triple,inner_add_left,Complex.add_re,total,sum_add_distrib]
  linarith only [ha,hb]

theorem return_exact (hG : ∀ k l v, G l v k = G k l v)
    (hF : ∀ k l v, F k l v ≠ 0 → σ^2 ≤ sumSq k l v) (hσ : 0 < σ) :
    𝑉 * pairing (coefficient σ F) (fun k l v => (g (momentum k) : ℂ) • G k l v) =
      pairing F G := by
  let H := fun k l v => propagator σ k l v * (⟪triple F k l v,G k l v⟫_ℂ).re
  have hr (k l v : Site L) : H l v k = H k l v := by
    unfold H
    rw [prop_rotate σ k l v,triple_rotate F k l v,hG k l v]
  have hv := volume_pos L
  have he : 𝑉 * pairing (coefficient σ F) (fun k l v => (g (momentum k) : ℂ) • G k l v) =
      total (fun k l v => height k^2*H k l v) := by
    simp only [pairing,total,mul_sum,coefficient,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
      Complex.re_ofReal_mul,height,sq_abs,H]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => sum_congr rfl fun v _ => ?_
    field_simp
  have hs : total (fun k l v => sumSq k l v*H k l v) = pairing (triple F) G := by
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => sum_congr rfl fun v _ => ?_
    dsimp only [H]
    by_cases hc : σ^2 ≤ sumSq k l v
    · rw [←mul_assoc,physical hc,mul_inv_cancel₀ ((sq_pos_of_pos hσ).trans_le hc).ne',one_mul]
    have hn (x y z : Site L) (hu : sumSq x y z = sumSq k l v) : F x y z = 0 :=
      by_contra fun he => hc ((hF x y z he).trans_eq hu)
    rw [triple,hn k l v rfl,hn l v k (by unfold sumSq;ring),hn v k l (by unfold sumSq;ring)]
    simp
  linarith only [he,distribute hr,hs,cycle_pair hG F]

end PairLog
end Moat
