module

public import Moat.FurrowFrame
public import Moat.AxialSplit

/-! # Annular extension of the axial probe to the smoothed radial mask
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Furrow

open Moat.Chords Moat.Shear Moat.Spectral Moat.Across Moat.EdgeMask Moat.Vane Moat.Quill
variable {L : ℕ} [NeZero L] {Z Y W X : Finset (Site L)}
    {α θ T β ε b t D d u s A : ℝ} {f m : Site L → ℝ} {n : ℕ}
    {k q : Site L} {o : Bool} {z : Size}
local notation "𝚫" => (2*(n:ℝ)*u)

local notation "𝒳" => Cloud.part L z.u
local notation "𝒴" => Aperture.disk L z.p
local notation "𝒲" => Aperture.disk L (z.p+16*z.s)
local notation "𝑭" => Vane.far (Cloud.part L z.u) 8 (3*z.α) (z.B*z.w/2)
local notation "𝑮" => broad (Cloud.part L z.u) 8 (3*z.α)
local notation "𝜑" => ratio (Cloud.part L z.u) 8 (3*z.α) (z.B*z.w/2)
local notation "𝜆" => Vane.radial (Cloud.part L z.u) 8 (2*z.σ)

open Moat.Patchwork
variable {v R : ℝ}
local notation "𝑬" => expand Y z.t (broad (Cloud.part L z.u) 8 (3*z.α))
local notation "𝑺" => Sill.send (2*z.α) Z (Aperture.disk L z.p)
    (expand Y z.t (broad (Cloud.part L z.u) 8 (3*z.α)))
local notation "𝑷" => Axial.mask W Y (z.θ/32) z.t
local notation "𝑨" => (1+z.ε)

def annulus (L : ℕ) [NeZero L] (z : Size) (o : Bool) (k : Site L) :=
  Vane.radial (Cloud.part L z.u) 8 (2*z.σ) k * tip (z.θ/32) o k -
    Axial.cap (z.θ/32) z.h₀ o k

def probe (W : Finset (Site L)) (z : Size) (o : Bool) :=
  Axial.list W (annulus L z o)

def shield (W : Finset (Site L)) (z : Size) (β : ℝ) :=
  Axial.parts W (fun o k => β*annulus L z o k)

theorem radial_live (h : Mesh L z) (hk : 𝜆 k ≠ 0) : height k ≤ 3*z.σ := by
  obtain ⟨q,hq,he⟩ := level_at h.small hk
  have hh : q ∈ shell L (2*z.σ) := by by_contra hn; exact he (by simp [Cloud.base,hn])
  have hv : height q ≤ 2*z.σ := mem_shell.mp hh
  linarith only [hq,change_g k q,gap_comm k q,h.shift,hv]

theorem annulus_zero (h : Mesh L z) (hk : height k ≤ z.h₀) (o : Bool) :
    annulus L z o k = 0 := by
  have hc : k ∈ shell L z.h₀ := mem_shell.mpr hk
  have hr : 𝜆 k = 1 := radial_one h.ready h.small (by linarith only [hk,h.core,h.shift])
  simp [annulus,hr,Axial.cap,cut,hc]

theorem annulus_unit (h : Mesh L z) (o : Bool) : UnitMask (annulus L z o) := by
  intro k
  by_cases hk : height k ≤ z.h₀
  · simp [annulus_zero h hk]
  have he : k ∉ shell L z.h₀ := fun he => hk (mem_shell.mp he)
  rw [annulus,Axial.cap,cut,if_neg he,sub_zero]
  exact unit_mul (level_unit (Cloud.base_unit _) _ _) (tip_unit _ _) k

theorem annulus_live (h : Mesh L z) (hk : annulus L z o k ≠ 0) :
    z.h₀ < height k ∧ height k ≤ 3*z.σ := by
  have he : ¬height k ≤ z.h₀ := fun he => hk (annulus_zero h he _)
  have hi : k ∉ shell L z.h₀ := fun hi => he (mem_shell.mp hi)
  rw [annulus,Axial.cap,cut,if_neg hi,sub_zero] at hk
  exact ⟨not_le.mp he,radial_live h (left_ne_zero_of_mul hk)⟩

theorem headroom (h : Mesh L z) (p : Frames z v R W Y Z) : 3*z.σ ≤ z.t/4 := by
  have ht : 4*z.w ≤ z.B*z.w := mul_le_mul_of_nonneg_right p.band h.width.le
  linarith only [ht,h.inner,p.width,h.width]

theorem axial_slice (h : Mesh L z) (p : Frames z v R W Y Z) (o : Bool) (j : Axial.Label L)
    (k : Site L) :
    (Receiver.groups (Axial.clip W (z.θ/32) z.h₀) + probe W z) o j k = 𝜆 k * 𝑷 o j k := by
  have he : 𝜆 k * EdgeMask.radial Y z.t k = 𝜆 k := by
    by_cases hk : 𝜆 k = 0
    · rw [hk,zero_mul]
    rw [inner p.radial ((radial_live h hk).trans (headroom h p)),mul_one]
  simp only [Pi.add_apply,Receiver.groups,Axial.clip,probe,Axial.list,Axial.mask,annulus,
    Axial.cap,expand]
  linear_combination - (tip (z.θ/32) o k * Axial.pair W j k) * he

end Furrow
end Moat
