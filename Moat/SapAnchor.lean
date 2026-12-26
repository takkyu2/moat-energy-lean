module

public import Moat.SapSignal
public import Moat.FurrowUniform

/-! # The primary cap may be narrower than the set used for local occupation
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
def capSize (z : Size) (t₀ : ℝ) : Size := {z with h₀ := t₀}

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

local notation "𝔘" => Sill.give r i (groups 𝑪) V
local notation "𝔕" => Sap.rest r i i₀ 𝑪 𝖇 χ V V'
local notation "𝔙" => (V + Conduit.modulate χ Conduit.center V')
local notation "𝔗" => Sap.total r i i₀ 𝑪 𝖇 χ V V'
local notation "𝔇" => (3*(z.p+16*z.s)+2*((8:ℕ):ℝ)*z.u)

omit [NeZero L] in
theorem smaller (hs : Mesh L z) (ht : t₀ ≤ z.h₀) : Mesh L 𝓏 :=
  { hs with thin := ht.trans hs.thin, core := ht.trans hs.core }

theorem smaller_frame (p : Frames z v R W Y Z) : Frames 𝓏 v R W Y Z :=
  ⟨p.axial,p.radial,p.receiver,p.band,p.width,p.cap,p.first,p.second,p.size₁,p.size₂⟩

theorem near (hs : Mesh L z) (p : Frames z v R W Y Z) (hk : 𝝌 k ≠ 0) :
    gap k 0 ≤ 𝔇 :=
  le_of_not_gt fun h => hk ((Vane.values p.receiver hs.ready hs.small 8).2.2 k h)

theorem size_pos (hs : Mesh L z) (p : Frames z v R W Y Z) : 0 ≤ 𝔇 := by
  have h₀ := p.receiver.frame.1
  have h₁ := hs.move
  have h₂ := p.receiver.wide
  norm_num
  linarith

set_option maxHeartbeats 600000 in
theorem read (hs : Mesh L z) (p : Frames z v R W Y Z) (ht : t₀ ≤ z.h₀)
    (hr : 1 < r) (hw : ∀ k, gap k 0 ≤ 2*D → χ k = 1) (hD : 2*𝔇+28*v ≤ D) :
    Sieve.near 𝝌 r 𝜇 𝒈 𝑭 𝑯 𝔘 ψ +
      score r z.t (flat (Relay.privateList r j 𝔽 𝔙)) (pairedMask z W Y Z) ψ =
      Sill.target 𝝌 r 𝑭 𝔗 ψ - Sieve.near 𝝌 r 𝜇 𝒈 𝑭 𝑯 𝔕 ψ := by
  have he := Furrow.input (smaller hs ht) (smaller_frame p) hr j 𝔙 ψ
  refine (congrArg (_ + ·) he).trans ?_
  exact Sap.signal (M:=V) (M':=V') (i₀:=i) (i₁:=i₀) (θ:=z.θ/32) (t:=t₀)
    (H:=annulus L 𝓏) (ψ:=ψ) (Z₀:=Z) (X:=𝒳) (Y:=𝒴) (W:=𝒲) (n:=8)
    hr p.axial hw (size_pos hs p) hD (fun _ => near hs p)
    (show 0 < 2*z.α by have := hs.grid.angle;positivity) 𝜇 Tariff.band 𝑭 𝑯

end Sap
end Moat
