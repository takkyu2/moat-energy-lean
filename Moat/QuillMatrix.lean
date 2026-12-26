module

public import Moat.QuillBounds

/-! # Eight differences of the realized high-frequency source on the axial record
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

def returnCost (z : Size) (A : ℝ) :=
  10*Tray.offset 8 (4^8) (A*π) (normHigh 8 (2*z.α) z.w z.wide) z.α z.σ z.wide

theorem returned (s : Mesh L z) (hz : Plateau.Window z.s z.p z.ε Z)
    (hf : Tray.Soft z.d 1 8 f) (hf' : Tariff.Supported (2*z.α) z.B z.w f)
    (ha : 0 ≤ A) (hF : Patchwork.Ends (2*z.α) (z.θ/4) A F 𝕊)
    (hM : Patchwork.Data (2*z.α) (z.θ/4) A C z.t 𝕄) :
    Skein.Regular z.d (returnCost z A) 8 (Flux.matrix z.σ 𝔪 (Flux.collapse 𝕎 𝔽)) := by
  have hα := s.grid.angle
  have ht : z.u ≤ 1 := by linarith only [s.top]
  have hσ := s.inner.trans s.tiny
  have hh := lifted (f:=f) s hz hF hM
  have hq := Vane.high_diff hz (by positivity : 0 < 2*z.α) s.angle s.width s.eps s.back
    s.move ht s.step s.smooth s.wave s.factor s.broad hf hf'
  have hw := Vane.weight (Compass.folded (Compass.sheets hM)) ha s.move ht s.step s.smooth 8
  have he := Vane.escape_soft s.move ht s.step s.smooth z.θ (2*z.σ) 8
  have hn : 0 ≤ normHigh 8 (2*z.α) z.w z.wide := by
    unfold normHigh ripple normLow
    positivity
  refine Tray.matrix s.step s.wave s.short s.path hσ s.positive s.unit s.logs s.strict s.large
    (by linarith only [s.angle]) s.wide s.remote (weaken s hh.1 hh.2).1 s.grid ?_ ?_
    hw (fun j => hq j.1) (Tray.negative_pair he) (by positivity) (by positivity) hn
  · intro i j q hv
    have hk := (hf'.2 q (high_live hv)).2
    have hb := s.broad
    norm_num at hb ⊢
    linarith only [hk,hb,Atlas.step_pos L]
  intro k p q i j hm hi _
  exact Quill.cutoff s hh.1 hm hi q

end Quill
end Moat
