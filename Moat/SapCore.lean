module

public import Moat.SapAnchor
public import Moat.CedarMask

/-! # Direct control of the small exchange column on the axial annulus
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Sap
open Moat.Furrow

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
variable {t₀ : ℝ} {χ : Site L → ℝ}
    {V' : Site L → Bool × Axial.Label L → Op I (Site L)}
local notation "𝓏" => capSize z t₀
local notation "𝑪" => Axial.clip W (z.θ/32) t₀
local notation "𝖊" => Furrow.shield W 𝓏 β
local notation "𝖇" => Furrow.probe W 𝓏
local notation "𝜇" => Tray.distribution (Cloud.part L z.u) 8
local notation "𝑯" => Tariff.low (2*z.α) z.B z.w
local notation "𝑸" => Vane.high (Cloud.part L z.u) 8 (2*z.α) z.B z.w
    (Aperture.disk L z.p) (Aperture.disk L (z.p+16*z.s)) (Tray.distribution (Cloud.part L z.u) 8)
    (Vane.far (Cloud.part L z.u) 8 (3*z.α) (z.B*z.w/2))
local notation "𝝌" => Vane.window (Cloud.part L z.u) 8 Z (Aperture.disk L z.p) (Aperture.disk L (z.p+16*z.s))
local notation "𝝃" => Vane.escape (Cloud.part L z.u) 8 z.θ (2*z.σ)
local notation "𝒈" => (fun k : Site L => Tariff.band k * Vane.far (Cloud.part L z.u) 8 (3*z.α) (z.B*z.w/2) k)

variable {V : Site L → Bool × Axial.Label L → Op I (Site L)}
local notation "𝔽" => Receiver.byAxis (Axial.Label L) (Vane.high (Cloud.part L z.u) 8 (2*z.α) z.B z.w
    (Aperture.disk L z.p) (Aperture.disk L (z.p+16*z.s)) (Tray.distribution (Cloud.part L z.u) 8)
    (Vane.far (Cloud.part L z.u) 8 (3*z.α) (z.B*z.w/2)))

local notation "𝕎" => Tray.run (Cloud.part L z.u)
    (Receiver.fold (Patchwork.lift (2*z.α) (constant z W) (Patchwork.couple (Axial.mask W Y (z.θ/32) z.t)
      (Sill.send (2*z.α) Z (Aperture.disk L z.p) (EdgeMask.expand Y z.t (broad (Cloud.part L z.u) 8 (3*z.α))))))) 8
local notation "𝔪" => (fun k p : Site L => -(Vane.escape (Cloud.part L z.u) 8 z.θ (2*z.σ) k *
    Vane.escape (Cloud.part L z.u) 8 z.θ (2*z.σ) p))

variable {τ h' E G κ : ℝ} {N n₀ j₁ m₁ : ℕ}
local notation "𝒯" => Trellis.Widths L h' z.u τ (z.B*z.w/4) (3*z.σ) z.t j₁ n₀ m₁
local notation "𝓚" => Trellis.charge L N j₁ n₀ m₁ (2*z.α) (1+z.ε) Conduit.frameBudget κ E z.t
    h' z.u τ (z.B*z.w/4) (3*z.σ) (kinetic ψ)

variable {B₀ : ℝ}
local notation "𝕯" => (Mirror.fee I r * (Beacon.rowCost*(v*(3*z.σ)))/g₀ + 1/β^2)

variable {η ρ Δ H₀ : ℝ}
local notation "𝑳" => (Mica.leading η/z.w)
local notation "𝒀" => ((1+z.ε)^3*(Mica.price a z.w η*z.w))


variable {r₀ b₀ : ℝ}
local notation "𝒁" => Cloud.pieces L r₀
local notation "𝒬" => Roving.grid 𝒁 𝑸
local notation "𝔇" => (3*(z.p+16*z.s)+2*((8:ℕ):ℝ)*z.u)

local notation "𝒇" => Axial.core (L:=L) (z.θ/32) t₀
local notation "𝒖" => Cedar.sleeve L (z.θ/32) z.u z.σ
local notation "𝒉" => (𝒖 - 𝒇)
local notation "𝒮₀" => Spectral.edges L (16*z.δ^2) t₀

omit [NeZero L] in
theorem angle_cap (hs : Mesh L z) : 2*(z.θ/32) ≤ 1/4 := by
  linarith only [hs.angle,hs.margin,hs.grid.narrow]

theorem core_unit (hs : Mesh L z) (ht : t₀ ≤ z.h₀) : UnitMask 𝒇 :=
  Axial.core_unit (by have := hs.tip; positivity) (angle_cap hs)
    (by linarith only [ht,hs.core,Furrow.small hs])

theorem core_charge (hs : Mesh L z) (ht : t₀ ≤ z.h₀) (hd : 20*z.δ ≤ z.θ/32)
    (ψ : Wave (Site L)) :
    Spectral.occ ψ 𝒮₀ ≤ Spectral.mass ψ 𝒇 := by
  have he (k : Site L) (hk : k ∈ 𝒮₀) : 1 ≤ 𝒇 k := by
    obtain ⟨hh,o,ho⟩ := near_tip hs.concentration (ht.trans hs.thin) hk
    rw [Cedar.cap_eq,ite_eq_left hh,Cedar.tips]
    exact (tip_core (by have := hs.tip; positivity) (ho.trans hd)).symm.le.trans
      (single_le_sum (f:=fun o => tip (z.θ/32) o k) (fun u _ => (tip_unit _ u k).1) (mem_univ o))
  simpa using Spectral.sum_mass_ge ψ (fun _ : Unit => 𝒇) (S:=𝒮₀) (A:=1)
    (fun k hk => by simpa using (one_le_pow₀ (he k hk) (n:=2)))

theorem core_upper (hs : Mesh L z) (ht : t₀ ≤ z.h₀) (hψ : State .hard N ψ) :
    Spectral.mass ψ 𝒇 ≤ (N:ℝ) := by
  have hh := mass_bound ψ 𝒇 (S:=univ) (a:=1) (fun k hk => (hk (mem_univ k)).elim)
    (fun k => by rw [abs_of_nonneg ((core_unit hs ht k).1)]; exact (core_unit hs ht k).2)
  rw [one_pow,one_mul] at hh
  exact hh.trans (occ_le hψ _)

theorem annulus (hs : Mesh L z) (ht : t₀ ≤ z.h₀) (k : Site L) :
    (0 ≤ 𝒉 k ∧ 𝒉 k ≤ 1) ∧ (𝒉 k ≠ 0 → t₀ < height k ∧ height k ≤ 3*z.σ) := by
  have hu := hs.move
  have h₂ : 2*((6:ℕ):ℝ)*z.u ≤ z.σ := by
    have he := hs.shift
    norm_num at he ⊢
    linarith only [he,hu]
  by_cases hk : height k ≤ t₀
  · have he : 𝒉 k = 0 := by
      rw [Pi.sub_apply,Cedar.sleeve,Cedar.cap_eq,ite_eq_left hk,
        Vane.radial_one hs.ready hs.small (by linarith only [hk,ht,hs.core,h₂]),one_mul,sub_self]
    simp [he]
  by_cases hz : 𝒉 k = 0
  · simp [hz]
  rw [Pi.sub_apply,Cedar.cap_eq,ite_eq_right hk,sub_zero] at hz ⊢
  have hh : height k ≤ 3*z.σ := by
    obtain ⟨p,hp,he⟩ := Vane.level_at hs.small (left_ne_zero_of_mul hz)
    have hh : height p ≤ 2*z.σ :=
      mem_shell.mp (by by_contra hn; exact he (by simp [Cloud.base,hn]))
    linarith only [h₂,hp,hh,change_g k p,gap_comm p k]
  have ht' := Cedar.tips_unit (by have := hs.tip; positivity : 0 < z.θ/32) (angle_cap hs)
    (show height k ≤ 1/4 by linarith only [hh,Furrow.small hs])
  have hr := Vane.level_unit (Cloud.base_unit (shell L (2*z.σ))) 𝒳 6 k
  exact ⟨⟨mul_nonneg hr.1 ht'.1,(mul_le_of_le_one_right hr.1 ht'.2).trans hr.2⟩,
    fun _ => ⟨lt_of_not_ge hk,hh⟩⟩

theorem annulus_mass (hs : Mesh L z) (ht : t₀ ≤ z.h₀) (ht₀ : 0 < t₀)
    (ψ : Wave (Site L)) : Spectral.mass ψ 𝒉 ≤ kinetic ψ/t₀^2 := by
  let S := univ \ shell L t₀
  have hh := mass_bound ψ 𝒉 (S:=S) (a:=1) (fun k hk => by
    by_contra he
    exact hk (mem_sdiff.mpr ⟨mem_univ _,fun h => ((annulus hs ht k).2 he).1.not_ge (mem_shell.mp h)⟩))
    (fun k => by rw [abs_of_nonneg (annulus hs ht k).1.1]; exact (annulus hs ht k).1.2)
  rw [one_pow,one_mul] at hh
  exact hh.trans (occ_tail ψ ht₀ (fun _ hk => (mem_sdiff.mp hk).2))

end Sap
end Moat
