module

public import Moat.AxialShare

/-! # The actual taper occupies a vanishing fraction of the density scale
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Axial
open Moat.Chords Moat.Cloud Moat.Aperture Moat.Spectral
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}
variable {Z Y W : Finset (Site L)} {s ε b : ℝ} {n : ℕ}
open Moat.Pane
variable {x y z i j : Site L} {f g : Site L → ℝ} {X P H : ℝ}
open Moat.EdgeMask Moat.Shear
variable {o : Bool} {θ R u : ℝ}

theorem edge_mem (hθ : 0 < θ) (ht : t ≤ 1/4) (ht' : t ≤ θ^2)
    (hk : cap θ t o k ≠ 0) : k ∈ edges L (9*θ^2) t := by
  obtain ⟨hu,hv⟩ := cap_live hθ hk
  have hs := mem_shell.mpr hu
  have hx := abs_le.mp (Thin.equation (mem_shell.mp hs))
  have he (i : ZMod L) (hi : |Chords.s i| ≤ 2*θ) (hj : -(1/2) ≤ Chords.c i) :
      1-Chords.c i ≤ 8*θ^2 := by
    have hc := (abs_le.mp (c_range i)).2
    have hq := pow_le_pow_left₀ (abs_nonneg _) hi 2
    rw [sq_abs] at hq
    linarith only [hq,cs i,mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hj)]
  have ha := (abs_le.mp (c_range k.1)).2
  have hb := (abs_le.mp (c_range k.2)).2
  cases o
  · exact mem_union_left _ (mem_filter.mpr ⟨hs,show |Chords.c k.1-0| ≤ 2*(9*θ^2) by
      have hh := he k.2 hv (by linarith only [ht,hx,ha])
      rw [abs_le]
      constructor <;> linarith only [hx,hb,hh,ht',sq_nonneg θ]⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨hs,show |Chords.c k.1-1| ≤ 2*(9*θ^2) by
    have hh := he k.1 hv (by linarith only [ht,hx,hb])
    rw [abs_le]
    constructor <;> linarith only [ha,hh,sq_nonneg θ]⟩)

theorem area_core (hθ : 0 < θ) (hθ' : 2*θ ≤ 1/4) (ht : 0 < t)
    (ht' : t ≤ θ^2) (hl : 1 ≤ t*L) :
    area (core (L:=L) θ t) ≤ 288*θ*t*volume L := by
  have h₀ : t ≤ 1/4 := by nlinarith
  have hc := edges_card (by nlinarith : 9*θ^2 ≤ 1) ht h₀ (by linarith) hl
  have he : √(9*θ^2) = 3*θ := by
    rw [show 9*θ^2=(3*θ)^2 by ring,sqrt_sq (by positivity)]
  rw [he] at hc
  refine (area_bound _ (S:=edges L (9*θ^2) t) (a:=1) ?_ ?_).trans (by linarith only [hc])
  · intro k hk
    exact sum_eq_zero fun o _ => by_contra fun ho => hk (edge_mem hθ h₀ ht' ho)
  intro k
  have hu := core_unit hθ hθ' h₀ k
  exact (abs_of_nonneg hu.1).trans_le hu.2

theorem full_area {δ H : ℝ} {x z : ℝ} (p : Ascent.Zone x z)
    (hd : 0 < δ) (hH : 1 ≤ H) (hd' : Crest.angular δ x z ≤ 1/1000)
    (ht : 100000000*Crest.depth H x z ≤ (Crest.angular δ x z)^2)
    (hl : 1 ≤ Crest.depth H x z*L) :
    area (core (L:=L) (10*Crest.angular δ x z) (Crest.depth H x z)) ≤
      2880*δ*H*x^4*volume L := by
  have hz := p.zpos
  have h := Crest.width_pos p hd
  have h₁ := Crest.depth_pos p hH
  refine (area_core (by positivity : 0 < 10*Crest.angular δ x z) (by linarith)
    h₁ (by linarith) hl).trans_eq ?_
  rw [Crest.angular,Crest.depth]
  field_simp
  ring

end Axial
end Moat
