module

public import Moat.QuillFacts

/-! # Inactive axial records and automatic cutoff for the realized smoothed kernels
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Quill

open Moat.Chords Moat.Shear Moat.Compass Moat.Vane Moat.Spectral
variable {L : ℕ} [NeZero L] {I J : Type} [Fintype I] [Fintype J]
    {Z : Finset (Site L)} {a b c h r D : ℝ} {k p q v : Site L}
local notation "𝑉" => volume L

variable {z : Size} {f : Site L → ℝ} {o : Bool}
local notation "𝒳" => Cloud.part L z.u
local notation "𝒴" => Aperture.disk L z.p
local notation "𝒲" => Aperture.disk L (z.p+16*z.s)
local notation "𝜇" => Tray.distribution (Cloud.part L z.u) 8
local notation "𝑯" => Tariff.low (2*z.α) z.B z.w
local notation "𝑸" => Vane.high (Cloud.part L z.u) 8 (2*z.α) z.B z.w
    (Aperture.disk L z.p) (Aperture.disk L (z.p+16*z.s)) (Tray.distribution (Cloud.part L z.u) 8) f
local notation "𝝌" => Vane.window (Cloud.part L z.u) 8 Z (Aperture.disk L z.p) (Aperture.disk L (z.p+16*z.s))
local notation "𝝃" => Vane.escape (Cloud.part L z.u) 8 z.θ (2*z.σ)
local notation "𝒮" => Spectral.edges L (16*z.δ^2) z.h₀

variable {F : Bool → J → Site L → ℝ} {m : Site L → ℝ} {A C : ℝ}
local notation "𝕊" => Sill.send (2*z.α) Z (Aperture.disk L z.p) m
local notation "𝕄" => Patchwork.couple F (Sill.send (2*z.α) Z (Aperture.disk L z.p) m)
local notation "𝕎" => Tray.run (Cloud.part L z.u)
    (Receiver.fold (Patchwork.lift (2*z.α) C (Patchwork.couple F (Sill.send (2*z.α) Z (Aperture.disk L z.p) m)))) 8
local notation "𝔽" => Receiver.byAxis J (Vane.high (Cloud.part L z.u) 8 (2*z.α) z.B z.w
    (Aperture.disk L z.p) (Aperture.disk L (z.p+16*z.s)) (Tray.distribution (Cloud.part L z.u) 8) f)
local notation "𝔪" => (fun k p : Site L => -(Vane.escape (Cloud.part L z.u) 8 z.θ (2*z.σ) k *
    Vane.escape (Cloud.part L z.u) 8 z.θ (2*z.σ) p))

theorem high_live {j : Bool × J} (hv : 𝔽 j p v ≠ 0) : f v ≠ 0 := by
  intro he
  exact hv (by simp [Receiver.byAxis,Vane.high,Vane.receive,he])

theorem excluded (s : Mesh L z) (hm : 𝔪 k p ≠ 0) : k ∉ 𝒮 ∧ p ∉ 𝒮 := by
  have hx : z.h₀+2*(8:ℕ)*z.u ≤ 2*z.σ := by linarith only [s.core,s.shift]
  have hh : 𝝃 k * 𝝃 p ≠ 0 := neg_ne_zero.mp hm
  exact ⟨Vane.idle s.ready s.small s.tip s.concentration s.thin s.high hx (left_ne_zero_of_mul hh),
    Vane.idle s.ready s.small s.tip s.concentration s.thin s.high hx (right_ne_zero_of_mul hh)⟩

theorem lifted (s : Mesh L z) (hz : Plateau.Window z.s z.p z.ε Z)
    (hF : Patchwork.Ends (2*z.α) (z.θ/4) A F 𝕊)
    (hM : Patchwork.Data (2*z.α) (z.θ/4) A C z.t 𝕄) :
    Sheets z.α z.θ z.totalWidth A 𝕎 ∧ Reads z.α z.θ z.totalWidth z.angle 𝕎 𝔽 :=
  Vane.lifted (B:=z.B) (w:=z.w) (n:=8) (μ:=𝜇) (f:=f) hz s.ready s.small hF hM

theorem cutoff (s : Mesh L z) (hW : Sheets z.α z.θ z.totalWidth A 𝕎)
    {i : (Bool × J) × Site L} (hm : 𝔪 k p ≠ 0) (hi : 𝕎 (k+p) i ≠ 0) (v : Site L) :
    z.σ^2 ≤ PairLog.sumSq k p v := by
  have hw : 0 ≤ z.totalWidth := by
    unfold Size.totalWidth
    exact add_nonneg s.low (mul_nonneg (by positivity) s.move.le)
  exact Vane.cutoff s.ready s.small s.tip s.grid.angle
    (s.margin.trans (s.grid.narrow.trans (by linarith only [s.grid.angle])))
    hW (fun he => hi (congrFun he i)) (le_add_of_nonneg_right s.narrow.le)
    s.narrow (le_add_of_nonneg_left hw) s.close (by linarith only [s.shift]) hm v

end Quill
end Moat
