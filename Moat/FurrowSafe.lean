module

public import Moat.AegisSupply
public import Moat.FurrowGram
public import Moat.FurrowPaired

/-! # The norm of the supplemental signal is charged to a thin slice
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

open Moat.Mirror Moat.Axial Moat.Receiver
variable {I H : Type} [Fintype I] [Fintype H] [Nonempty I]
    {a c g₀ r h K Y₀ β₀ : ℝ} {ψ : Wave (Site L)} {Q : Bool → H → Site L → ℝ}
    {f₀ : Site L → ℝ} {i j l i₀ j₀ l₀ : I} {h₀ : 0 < g₀} {hc : 0 < c}
local notation "𝑉" => volume L
local notation "𝒮" => Spectral.edges L (16*z.δ^2) z.h₀
local notation "𝑪" => Axial.clip W (z.θ/32) z.h₀
local notation "𝖊" => shield W z β
local notation "𝔘" => Aegis.front z.d r t i i₀ j l j₀ l₀ (Axial.clip W (z.θ/32) z.h₀)
    (shield W z β) Q f₀ (Spectral.edges L (16*z.δ^2) z.h₀) h₀ hc
local notation "𝔙" => Aegis.rear z.d r t i i₀ j l j₀ l₀ (Axial.clip W (z.θ/32) z.h₀)
    (shield W z β) Q f₀ (Spectral.edges L (16*z.δ^2) z.h₀) h₀ hc
local notation "𝔕" => Sill.give r i₀ (probe W z)
    (Aegis.rear z.d r t i i₀ j l j₀ l₀ (Axial.clip W (z.θ/32) z.h₀)
    (shield W z β) Q f₀ (Spectral.edges L (16*z.δ^2) z.h₀) h₀ hc)

theorem small (s₀ : Mesh L z) : 3*z.σ ≤ 1/100 := by
  have he := mul_le_mul s₀.angle s₀.angle (by have := s₀.grid.angle;positivity) zero_le_one
  linarith only [he,s₀.remote,s₀.wide]

theorem distinct (s₀ : Mesh L z) (p : Frames z v R W Y Z) :
    Receiver.disjoint 𝑪 :=
  Axial.apart (paired_ends s₀ p) p.radial (by
    linarith only [s₀.core,s₀.narrow,headroom s₀ p])

theorem safe (s₀ : Mesh L z) (p : Frames z v R W Y Z) (hr : 1 < r)
    (hf : Mirror.fee I r*(area f₀/volume L) ≤ c) (hβ : 0 < β) :
    (∀ o y, idle r (𝔕 o y)) ∧
    ∀ o y x, ‖𝔕 o y x‖^2 ≤ (Mirror.fee I r * (Beacon.rowCost*(v*(3*z.σ)))/g₀ + 1/β^2)*‖x‖^2 := by
  have hv := p.axial.1
  have hu := s₀.narrow
  have hb := Beacon.rowCost_pos
  have hl : 1 ≤ 3*z.σ*L := by linarith only [s₀.large]
  have hur : 3*z.σ ≤ 14*v := by linarith only [headroom s₀ p,p.first,hv]
  exact Aegis.supply (ha:=h₀) (hc:=hc) (i:=i) (j:=j) (o:=i₀) (l:=l) (m:=j₀) (n:=l₀)
    (d:=z.d) (s:=t) (P:=𝑪) (Q:=Q) (e:=𝖊) (S:=𝒮) (B:=probe W z)
    hr hf hβ (by positivity) (rows s₀ p.axial (by positivity) (small s₀) hur le_rfl hl)
    (fun o y => protection r β t W z i₀ j Q y o)

theorem charge (s₀ : Mesh L z) (p : Frames z v R W Y Z) (β : ℝ) (ψ : Wave (Site L)) :
    ∑ k, Spectral.mass ψ (shield W z β k) ≤ 2*β^2*Spectral.occ ψ (univ \ 𝒮) := by
  rw [shield,parts_mass p.axial]
  apply sum_mass_le
  · intro o k hk
    have h₁ : k ∈ 𝒮 := by simpa using hk
    have h₂ : height k ≤ z.h₀ := (Vane.near_tip s₀.concentration s₀.thin h₁).1
    simp [annulus_zero s₀ h₂]
  intro k
  have he (o : Bool) : (β*annulus L z o k)^2 ≤ β^2 := by
    have hv := annulus_unit s₀ o k
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) ((Screen.unit_sq hv.1 hv.2).trans hv.2)
  rw [Fintype.sum_bool,two_mul]
  exact add_le_add (he _) (he _)

end Furrow
end Moat
