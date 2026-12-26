module

public import Moat.SpokeCompare

/-! # Separate the two summable radial tails from the cost of the angular endpoints
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Spoke
open Moat.Chords Moat.Cloud Moat.Pane Moat.Across Moat.Spectral Moat.SpanPair
open Moat.Dual Moat.Localized Moat.Aperture Moat.Prism Moat.Glide

variable {L : ℕ} [NeZero L] {k q z i l : Site L}
    {Z Y S R D : Finset (Site L)} {r d t h τ δ a b A B C : ℝ}
    {f g m : Site L → ℝ} {F J : Site L → Site L → ℝ}
    {ψ : Wave (Site L)} {M : Family L Unit (Site L)}

open Moat.Jet

open Moat.Ribbon
variable {j n : ℕ} {K : Square L}


def test (ψ : Wave (Site L)) (M : Family L Unit (Site L))
    (Z : Finset (Site L)) (f m : Site L → ℝ) (r τ h : ℝ) :=
  bundle ψ M (adj Z f m - Glide.target Z f m r τ h)

theorem sym (ψ : Wave (Site L)) (M : Family L Unit (Site L))
    (Z : Finset (Site L)) (f m : Site L → ℝ) (r τ h : ℝ) :
    Spectral.Symmetric (test ψ M Z f m r τ h) := by
  intro k q
  simp only [test,bundle,Fintype.sum_unique,Pi.sub_apply,target_value]
  exact sum_congr rfl fun _ _ => by
    rw [adj,adj,patched_flip Z f m k q,lifted_sym _ _ k q,atom_comm _ _ k q]

theorem detected (p : Slice L h t r d τ) (hw : Window r d τ Z f m)
    (ψ : Wave (Site L)) (M : Family L Unit (Site L)) :
    Detected (test ψ M Z f m r τ h) (Prism.zone L τ) t := by
  intro k hk q hq he
  by_contra hn
  apply he
  have h₀ : bundle ψ M (Glide.target Z f m r τ h) k q = 0 := by
    by_contra ha
    exact hn (target_detected hw.toSector ψ M p.pos p.inner p.tiny k hk q hq ha)
  have h₁ (i : Site L) : patched Z f m k q i = 0 := by
    by_contra hx
    have hv := hw.either hx
    change k ∈ shell L t at hk
    have ht := p.tpos
    have h₂ : height k ≤ t := mem_shell.mp hk
    have h₃ : height q ≤ t := mem_shell.mp hq
    refine hn (found p.tau ht p.tiny h₂ h₃ (to_anchor hv ?_ ?_ ?_ ?_ ?_ ?_)) <;>
      linarith only [ht,p.tiny,h₂,h₃,dist_zero τ (k+q)]
  simp only [bundle,Fintype.sum_unique] at h₀
  simp only [test,bundle,Fintype.sum_unique,Pi.sub_apply,adj,h₁,zero_div,zero_sub,neg_mul,
    sum_neg_distrib,h₀,neg_zero]

def base (ψ : Wave (Site L)) (h r d τ : ℝ) :=
  10^154*(√(volume L/τ)+angular d τ/(r*τ)*√(fund ψ h univ))

def toll (ψ : Wave (Site L)) (h r τ : ℝ) :=
  10^155*h*(√(fund ψ h (Prism.zone L τ))*√(fund ψ h univ))/(r*τ)

theorem base_pos (ψ : Wave (Site L)) (h d : ℝ) (hr : 0 < r) (hτ : 0 < τ) :
    0 ≤ base ψ h r d τ := by unfold base angular;positivity

theorem toll_pos (ψ : Wave (Site L)) (hh : 0 < h) (hr : 0 < r) (hτ : 0 < τ) :
    0 ≤ toll ψ h r τ := by unfold toll;positivity

theorem raw (hψ : ‖ψ‖ = 1) (hm : Free M) (p : Slice L h t r d τ)
    (hw : Window r d τ Z f m) :
    Raw ψ (test ψ M Z f m r τ h) h t (base ψ h r d τ)
      (10^154*radial h t r τ/(r*τ)) := by
  have ht := p.tpos
  have hr := p.rpos
  have hτ := p.tau
  intro S R hS hR
  refine (estimate hψ hm p hw hS hR).trans (mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _))
  rw [cost,loss,base]
  have hv := budget_mono ψ h (subset_univ R)
  have ha : 0 ≤ angular d τ := by unfold angular;positivity
  refine le_trans (b:=10^154*(t*√(volume L/τ)+
    (angular d τ*(t/(r*τ))*√(fund ψ h univ)+radial h t r τ*(t/(r*τ))*√(fund ψ h R)))) ?_
    (le_of_eq (by ring))
  rw [add_mul (angular ..),add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (add_le_add
    (mul_le_mul_of_nonneg_left hv (by positivity)) le_rfl)) (by positivity)

theorem bound (hψ : ‖ψ‖ = 1) (hm : Free M) (p : Slice L h t r d τ)
    (hw : Window r d τ Z f m) :
    Radial ψ (test ψ M Z f m r τ h) h t (2*base ψ h r d τ)
      (toll ψ h r τ*radial h t r τ) := by
  have ht := p.tpos
  have hr := p.rpos
  have hτ := p.tau
  have hh := p.pos
  have ha : 0 ≤ radial h t r τ := by unfold radial;positivity
  have he := (raw hψ hm p hw).radial hh ht (base_pos ψ h d hr hτ)
    (by positivity) (detected p hw ψ M)
  refine he.increase ht le_rfl ?_
  rw [toll]
  have hp : (8:ℝ)*10^154 ≤ 10^155 := by norm_num
  refine le_trans (b:=(8*10^154)*h*(√(fund ψ h (Prism.zone L τ))*√(fund ψ h univ)) /
    (r*τ)*radial h t r τ) (le_of_eq (by ring)) ?_
  gcongr

end Spoke
end Moat
