module

public import Moat.HazelDual
public import Moat.QuillJoint

/-! # Projected energy duality on the meshes of the logarithmic lower bound
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Hazel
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


def cost (z : Size) := Tray.directCost 6 (multiplier 6*(2*normLow (2*z.α) z.w)) z.wide

theorem cost_eq (z : Size) : cost z = multiplier 6 * Quill.directCost z := by
  unfold cost Quill.directCost Tray.directCost
  ring

theorem adapt (s : Mesh L z) (hz : Plateau.Window z.s z.p z.ε Z)
    (hf : Tray.Soft z.d 1 8 f) (hf' : Tariff.Supported (2*z.α) z.B z.w f) :
    Skein.Regular z.d (cost z) 6 (Tray.toSymbol (entries z.w 𝝌 f (Stem.mean 𝜇 𝑯))) := by
  have ht : z.u ≤ 1 := by linarith only [s.top]
  have hα := s.grid.angle
  have hi := Vane.low_diff (by positivity : 0 < 2*z.α) s.angle s.width
    s.move ht s.step s.smooth 8 z.B
  have hw := s.narrow.le.trans s.wide
  have hl : z.B*z.w + 4*(6:ℕ)*Atlas.step L ≤ z.wide := by
    have hb := s.broad
    norm_num at hb ⊢
    linarith only [hb,Atlas.step_pos L]
  have hχ := Vane.soft hz s.move ht s.step s.smooth 8
  have hst : 32*(6:ℕ)*Atlas.step L ≤ z.w := by
    have hp := s.path
    norm_num at hp ⊢
    linarith only [hp,Atlas.step_pos L,s.inner]
  exact Hazel.regular s.step s.wave (s.short.trans s.inner) hst hw s.enough (by unfold normLow;positivity) hl
    (fun k hk => (hf'.2 k hk).2)
    (fun g hg x => (hχ g hg x).shorter (by decide))
    (fun g hg x => (hf g hg x).shorter (by decide))
    (fun g hg x => (hi g hg x).shorter (by decide))

variable [Nonempty I]
set_option maxHeartbeats 1000000 in
theorem mesh (s : Mesh L z) (hz : Plateau.Window z.s z.p z.ε Z)
    (hf : Tray.Soft z.d 1 8 f) (hf' : Tariff.Supported (2*z.α) z.B z.w f)
    (hA : 0 ≤ A) (hF : Patchwork.Ends (2*z.α) (z.θ/4) A F 𝕊)
    (hM : Patchwork.Data (2*z.α) (z.θ/4) A C z.t 𝕄)
    (hr : 1 < r) (ha : 0 ≤ a) (hh : 0 < h) (hh' : h ≤ 1) (i : I)
    (hu : ∀ x, Ray.aligned (fun o => U o x (record I r ψ)))
    (hβ : ∀ o, Spectral.area (𝑯 o : Site L → ℝ) ≤ β) (hY : ∀ o, radialPrice a z f o ≤ Y)
    (V : Site L → Bool × J → Op I (Site L)) :
    |Sieve.near 𝝌 r 𝜇 (fun k => g (momentum k)*f k) f 𝑯 U ψ +
      Orbit.test r 𝕎 (Relay.privateList r i 𝔽 V) 𝔪 ψ| ≤
      √(r*((1+a*(z.B*z.w)^2)/𝑉 * (β*Ray.quota r U ψ - loss z.w (Stem.mean 𝜇 𝑯) (Stem.input r U ψ))) +
        r^2*((2/𝑉)*(((1+z.e)*A)*(Y*Relay.energy r V ψ))) +
        Flux.defect a r h z.d (cost z) (returnCost z A) 𝒮 U V ψ) *
      √(Truncated.cost a ψ) := by
  have h₀ := lifted (f:=f) s hz hF hM
  obtain ⟨hw,hq⟩ := weaken s h₀.1 h₀.2
  have hi := (Vane.values hz s.ready s.small 8).1.unit
  have hn : ∀ p, f p ≠ 0 → p ∉ 𝒮 :=
    fun _ hp => far_idle hf' s.concentration s.thin s.small_tip hp
  refine Hazel.joint hr ha s.narrow i s.step s.wave hh hh' hn
    (fun _ _ _ _ _ hv => hn _ (high_live hv)) (fun _ _ hm => excluded s hm)
    (fun _ _ q _ _ hm hw _ => cutoff s h₀.1 hm hw q)
    (adapt s hz hf hf') (returned s hz hf hf' hA hF hM)
    (fun k => (abs_of_nonneg (hi k).1).trans_le (hi k).2)
    (fun k => (abs_of_nonneg (hf'.1 k).1).trans_le (hf'.1 k).2)
    (fun k hk => (hf'.2 k hk).2) (Tray.nonnegative 𝒳 8) (Tray.probability s.ready 8)
    hu hβ (s.inner.trans s.tiny) s.width s.tiny s.positive s.unit s.log_bound s.strict s.large
    s.fine (by linarith only [s.angle]) hA s.grid₀ hw hq s.slope
    (fun _ _ _ hv => far_side s hf' hv) (tally s hz ha hY) (mask_one (z:=z))

end Hazel
end Moat
