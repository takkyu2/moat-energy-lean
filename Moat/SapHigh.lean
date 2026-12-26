module

public import Moat.SapRemote
public import Moat.RovingBound

/-! # Pointwise support, population and area bounds for the secondary list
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

def highCost (z : Size) := 2*((1+z.ε)^3*Tariff.checkCost (2*z.α))

theorem high_narrow (hs : Mesh L z) (ht : 2*(z.p+16*z.s)+4*(8:ℕ)*z.u ≤ b₀) :
    Axial.Narrow b₀ (bothAxes (L:=L) 𝑸) := by
  rintro ⟨o,j⟩
  refine ⟨-j, fun v hv => ?_⟩
  simp only [bothAxes,Vane.high,receive] at hv
  obtain ⟨p,hp,he⟩ := Vane.reached hs.small (right_ne_zero_of_mul hv)
  have hu := (Plateau.back_live (r:=z.p) (s:=z.s) (q:=j) (k:=p)
    (right_ne_zero_of_mul he)).2
  linarith only [gap_tri v p (-j),gap_comm p v,ht,hp,hu]

theorem high_mass (hs : Mesh L z) (p : Frames z v R W Y Z)
    (htune : Mica.Tune L z η ρ Δ H₀) (hz : Pane.Frame r₀ 𝒁) (hψ : State .hard N ψ) :
    ∑ k, Spectral.mass ψ (bothAxes 𝒬 k) ≤ highCost z*N := by
  have hα := hs.grid.angle
  have hh (q : Site L) (hq : 𝜇 q ≠ 0) : gap q 0 ≤ Δ*z.w :=
    (Tray.width hs.small hq).trans htune.range
  have h₀ (o : Bool) (k : Site L) :
      ∑ j, (𝑸 o j k)^2 ≤ (1+z.ε)^3*Tariff.checkCost (2*z.α) :=
    (Vane.high_sq p.receiver (by positivity : 0 < 2*z.α) hs.eps hs.back hs.ready hs.small hs.drift
      z.B z.w 𝜇 𝑭 o k).trans
      (mul_le_mul_of_nonneg_left (Tariff.loss_le (by positivity) hs.angle hs.width hh
        htune.shift.2.2.1 (remote_support hs p.band)
        (Tray.nonnegative 𝒳 8) (Tray.probability hs.ready 8) o k) (by have := hs.eps; positivity))
  rw [Roving.mass_eq hz,←mode_mass hψ]
  refine Spectral.sum_mass_le (S:=univ) ψ (bothAxes 𝑸) (fun _ k hk => (hk (mem_univ k)).elim) ?_
  intro k
  rw [Fintype.sum_prod_type,Fintype.sum_bool,highCost,two_mul ((1+z.ε)^3*Tariff.checkCost (2*z.α))]
  exact add_le_add (h₀ true k) (h₀ false k)

theorem high_area (hs : Mesh L z) (p : Frames z v R W Y Z)
    (htune : Mica.Tune L z η ρ Δ H₀) (ha : 0 ≤ a) (hl : 0 < log (1/z.w))
    (hY : 𝒀 ≤ log (1/z.w)*b₀) (o : Bool) :
    ∑ j, area (𝑸 o j) ≤ b₀*volume L :=
  Furrow.area_list hs p.receiver ha (htune.high hs ha (remote_support hs p.band)) hl
    ((mul_le_mul_of_nonneg_right hY (volume_pos L).le).trans_eq (mul_assoc ..))
    (o,(0 : Axial.Label L))

end Sap
end Moat
