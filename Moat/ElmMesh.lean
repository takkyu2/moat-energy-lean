module

public import Moat.ElmAppend
public import Moat.TansyKinetic
public import Moat.CloveMesh

/-! # The corrected hard-core test on a mesh
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Elm
open Moat.Quill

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

open Moat.Mirror
variable {ψ : Wave (Site L)} {U : Bool → Mirror.Test I L} {V : Site L → Bool × J → Op I (Site L)}
    {β Y : ℝ}

variable [Nonempty I]


local notation "𝑮" => Flux.source (Flux.collapse 𝕎 𝔽) (Flux.incoming r V ψ)
variable {φ : Momentum → ℝ} {C₁ r₁ : ℝ} {Z₁ : Finset (Site L)}
    {T₁ : Skein.Input L (Bool × Axial.Label L) (Wave (Space I (Site L)))}
local notation "𝓐" => (Tansy.added (Cloud.part L z.u) Z₁ 8 z.w (z.w/(32*C₁)) z.α φ T₁)
local notation "𝓑" => (Tansy.major z C₁)
local notation "𝓖" => (Azalea.small a r z.d (Tansy.minor z C₁) T₁)
set_option maxHeartbeats 1750000

theorem mesh (s : Mesh L z) (hz : Plateau.Window z.s z.p z.ε Z)
    (hf : Tray.Soft z.d 1 8 f) (hf' : Tariff.Supported (2*z.α) z.B z.w f)
    (hA : 0 ≤ A) (hF : Patchwork.Ends (2*z.α) (z.θ/4) A F 𝕊)
    (hM : Patchwork.Data (2*z.α) (z.θ/4) A C z.t 𝕄)
    (hr : 1 < r) (ha : 0 ≤ a) (hh : 0 < h) (hh' : h ≤ 1) (i : I)
    (hu : ∀ x, Ray.aligned (fun o => U o x (record I r ψ)))
    (hβ : ∀ o, Spectral.area (𝑯 o : Site L → ℝ) ≤ β)
    (hZ₁ : Pane.Frame r₁ Z₁) (hd₁ : Offset.Tame C₁ φ)
    (hθ₁ : z.θ ≤ 1/16) (hσ₁ : z.σ ≤ z.θ^2) (hb₂ : z.σ < z.w/(32*C₁)) (hw₁ : 8*(C₁*z.w) ≤ 1/2)
    (hψ : Fits .hard ψ)
    (hp : PairLog.weighted a z.σ (Flux.outgoing 𝔪 (𝑮+𝓐)) ≤ Y) :
    |Sieve.near 𝝌 r 𝜇 (fun k => g (momentum k)*f k) f 𝑯 U ψ +
      Orbit.test r 𝕎 (Relay.privateList r i 𝔽 V) 𝔪 ψ| ≤
      (√(r*((1+a*(z.B*z.w)^2)/𝑉 * (β*Ray.quota r U ψ)) +
        r^2*Y +
        Flux.defect a r h z.d (directCost z) (returnCost z A+𝓑) 𝒮 U V ψ +
        leftover a r h z.d (returnCost z A+𝓑) 𝒮 T₁) + √𝓖) *
      √(Truncated.cost a ψ) := by
  have h₀ := lifted (f:=f) s hz hF hM
  have hi := (Vane.values hz s.ready s.small 8).1.unit
  have hn : ∀ p, f p ≠ 0 → p ∉ 𝒮 :=
    fun _ hp => far_idle hf' s.concentration s.thin s.small_tip hp
  rw [←Stem.direct,Flux.score hr]
  have h₁ := Quill.direct s hz hf hf'
  have h₂ := returned s hz hf hf' hA hF hM
  have h₃ := Stem.direct_bound ha (fun k => (abs_of_nonneg (hi k).1).trans_le (hi k).2)
    (fun k => (abs_of_nonneg (hf'.1 k).1).trans_le (hf'.1 k).2)
    (fun k hk => (hf'.2 k hk).2) (Tray.nonnegative 𝒳 8) (Tray.probability s.ready 8) hu hβ
  have hk := Tansy.kinetic (V:=𝑮) (T:=T₁) s hZ₁ hd₁ hθ₁ hσ₁ hb₂ hw₁
    hr ha hh hh' (Stem.off hn 𝝌 (Stem.mean 𝜇 𝑯) (Stem.input r U ψ))
    (Flux.inactive (W:=𝕎) (Q:=𝔽) (m:=𝔪) (fun _ _ _ _ _ hv => hn _ (high_live hv))
      (fun _ _ hm => excluded s hm) (Flux.incoming r V ψ))
    (Flux.cut (W:=𝕎) (Q:=𝔽) (m:=𝔪) (fun _ _ q _ _ hm hw _ => cutoff s h₀.1 hm hw q)
      (Flux.incoming r V ψ)) h₂ h₁ (Stem.built _ _ _ _) (Flux.built _ _ _ _) hψ
  refine hk.trans (mul_le_mul_of_nonneg_right (add_le_add (sqrt_le_sqrt ?_) le_rfl)
    (sqrt_nonneg _))
  rw [Elm.split,←add_assoc]
  exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₃ (by linarith only [hr]))
    (mul_le_mul_of_nonneg_left hp (sq_nonneg _))) le_rfl) le_rfl

end Elm
end Moat
