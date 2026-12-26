module

public import Moat.SeaweedKinetic
public import Moat.ElmMesh

/-! # Joint contact price on the measured source
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Seaweed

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

variable {W₁₀ W₁₁ : Type} [Fintype W₁₀] [Fintype W₁₁] {b₁₁ M₁₁ : ℝ}
    {J₀ : Skein.Symbol L W₁₀} {T₀ : Skein.Input L W₁₀ (Wave (Space I (Site L)))}
    {G₁ : Verbena.Symbol L W₁₁} {Q₁ : Verbena.Input L W₁₁ (Wave (Space I (Site L)))}
    {P₁ : Site L → Site L → Site L → Wave (Space I (Site L))} {i₁₁ : I}
local notation "𝓝₁" => (Ginkgo.transport r i₁₁ (Rowan.low 𝒮) P₁)
local notation "𝔗₁₁" => (Hemp.send r i₁₁ 𝒮 P₁)
local notation "𝑨₁₁" => (Ginkgo.send (fun _ _ => 1) P₁)

local notation "𝓓" => (2*(b₁₁+(returnCost z A+𝓑)))
local notation "𝓗" => (Verbena.lossFactor a*Verbena.remainder h z.d (directCost z) 𝓓 M₁₁
  (Aegis.main I r 𝒮) (Stem.input r U ψ)
  (Azalea.append T₀ (Azalea.append (Flux.incoming r V ψ) T₁)) Q₁)
set_option maxHeartbeats 3200000

variable {b₁₅ A₁₅ G₁₅ J₁₅ : ℝ} {D₁₅ : Site L → Wave (Site L)}
local notation "𝓥₁" => Flux.outgoing 𝔪 𝑮
local notation "𝓥₂" => Flux.outgoing 𝔪 𝓐
local notation "𝓔₁" => (r*((1+a*(z.B*z.w)^2)/𝑉 * (β*Ray.quota r U ψ)) + r^2*Y + 𝓗)
set_option maxHeartbeats 4000000
theorem mesh (s : Mesh L z) (hz : Plateau.Window z.s z.p z.ε Z)
    (hf : Tray.Soft z.d 1 8 f) (hf' : Tariff.Supported (2*z.α) z.B z.w f)
    (hA : 0 ≤ A) (hF : Patchwork.Ends (2*z.α) (z.θ/4) A F 𝕊)
    (hM : Patchwork.Data (2*z.α) (z.θ/4) A C z.t 𝕄)
    (hr : 1 < r) (hr' : r ≤ 2) (ha : 0 ≤ a) (hh : 0 < h) (hh' : h ≤ 1) (i : I)
    (hu : ∀ x, Ray.aligned (fun o => U o x (record I r ψ)))
    (hβ : ∀ o, Spectral.area (𝑯 o : Site L → ℝ) ≤ β)
    (hZ₁ : Pane.Frame r₁ Z₁) (hd₁ : Offset.Tame C₁ φ)
    (hθ₁ : z.θ ≤ 1/16) (hσ₁ : z.σ ≤ z.θ^2) (hb₂ : z.σ < z.w/(32*C₁)) (hw₁ : 8*(C₁*z.w) ≤ 1/2)
    (hc₁₁ : Rowan.Clear 𝒮 P₁) (hs₁₁ : ∀ k u p, P₁ k u p ≠ 0 → z.σ^2 ≤ Chords.height u^2)
    (hg₁₁ : Skein.Off 𝒮 𝓝₁)
    (hJ₁₁ : Skein.Wide z.d b₁₁ 8 J₀) (hG₁₁ : Verbena.Wide z.d M₁₁ 12 G₁)
    (hT₁₁ : Skein.build J₀ T₀ = Skein.bulk (PairLog.coefficient z.σ 𝔗₁₁))
    (hg₂₂ : Verbena.build G₁ Q₁ = Verbena.bulk (Ginkgo.coeff z.σ 𝑨₁₁))
    (hψ : Fits .hard ψ)
    (hp : PairLog.weighted a z.σ (𝔗₁₁+Flux.outgoing 𝔪 (𝑮+𝓐)) +
      r*Ginkgo.weightedSum a z.σ 𝑨₁₁ ≤ Y)
    (hb₁₅ : 0 < b₁₅) (h₁₅ : fit r z.σ 𝒮 D₁₅ 𝓥₁ A₁₅ G₁₅)
    (h₂₅ : excess r z.σ (𝔗₁₁+𝓥₂) 𝑨₁₁ ≤ J₁₅) :
    |Sieve.near 𝝌 r 𝜇 (fun k => g (momentum k)*f k) f 𝑯 U ψ +
      Orbit.test r 𝕎 (Relay.privateList r i 𝔽 V) 𝔪 ψ| ≤
      Seaweed.price r b₁₅ A₁₅ G₁₅ (z.B*z.w) J₁₅ 𝓗 𝓔₁ 𝓖
        (Nettle.expense b₁₅ ψ D₁₅) (Truncated.cost a ψ) := by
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
  have hk := Seaweed.kinetic (V:=𝑮) (T:=T₁) s hZ₁ hd₁ hθ₁ hσ₁ hb₂ hw₁
    hr hr' ha hh hh' (fun k p hk => ⟨hn _ (fun he => hk (by simp [Stem.front,he])),
      Stem.off hn 𝝌 (Stem.mean 𝜇 𝑯) (Stem.input r U ψ) k p hk⟩)
    (Flux.inactive (W:=𝕎) (Q:=𝔽) (m:=𝔪) (fun _ _ _ _ _ hv => hn _ (high_live hv))
      (fun _ _ hm => excluded s hm) (Flux.incoming r V ψ))
    (Flux.cut (W:=𝕎) (Q:=𝔽) (m:=𝔪) (fun _ _ q _ _ hm hw _ => cutoff s h₀.1 hm hw q)
      (Flux.incoming r V ψ)) h₂ h₁ (Stem.built _ _ _ _) (Flux.built _ _ _ _)
    hc₁₁ hs₁₁ hg₁₁ hJ₁₁ hG₁₁ hT₁₁ hg₂₂ hψ
    hb₁₅ (fun k p hk => (hf'.2 k (fun hz => hk (by simp [Stem.front,hz]))).2) h₁₅ h₂₅
  refine hk.trans (raise_price hb₁₅ le_rfl ?_)
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₃ (by linarith only [hr]))
    (mul_le_mul_of_nonneg_left hp (sq_nonneg _))) le_rfl

end Seaweed
end Moat
