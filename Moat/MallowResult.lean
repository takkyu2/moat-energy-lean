module

public import Moat.MallowPrice
public import Moat.MallowJoin

/-! # Sharp joint price for the trimer and quartet columns
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Mallow




open Moat.Quill Moat.Chords Moat.Shear Moat.Compass Moat.Vane Moat.Spectral
variable {L : ℕ} [NeZero L] {I : Type} [Fintype I]
    {Z : Finset (Site L)} {a b c h r D : ℝ} {k q v : Site L}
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

variable {F : Bool → (Axial.Label L) → Site L → ℝ} {m : Site L → ℝ} {A C : ℝ}
local notation "𝕊" => Sill.send (2*z.α) Z (Aperture.disk L z.p) m
local notation "𝕄" => Patchwork.couple F (Sill.send (2*z.α) Z (Aperture.disk L z.p) m)
local notation "𝕎" => Tray.run (Cloud.part L z.u)
    (Receiver.fold (Patchwork.lift (2*z.α) C (Patchwork.couple F (Sill.send (2*z.α) Z (Aperture.disk L z.p) m)))) 8
local notation "𝔽" => Receiver.byAxis (Axial.Label L) (Vane.high (Cloud.part L z.u) 8 (2*z.α) z.B z.w
    (Aperture.disk L z.p) (Aperture.disk L (z.p+16*z.s)) (Tray.distribution (Cloud.part L z.u) 8) f)
local notation "𝔪" => (fun k p : Site L => -(Vane.escape (Cloud.part L z.u) 8 z.θ (2*z.σ) k *
    Vane.escape (Cloud.part L z.u) 8 z.θ (2*z.σ) p))



open Moat.Flax Moat.Mirror Moat.Loam Moat.Wren
variable {Y : Bool → Site L → Wave (Space I (Site L))}
    {V : Site L → Bool × Axial.Label L → Op I (Site L)} {ψ : Wave (Site L)}
    {η ρ δ H p τ d ε n x : ℝ}
local notation "𝑴" => Flux.collapse 𝕎 𝔽
local notation "𝑻" => Flux.incoming r V ψ
local notation "𝑼" => Flux.source 𝑴 𝑻
local notation "𝑶" => (Loam.cut p z.w)
local notation "𝑹" => Flax.model p z.w n Y
local notation "𝑯₁" => (z.w/n*𝑉)
set_option maxHeartbeats 3000000

local notation "𝑫" => Flax.ceiling p (Balsa.bound p)

local notation "𝒓" => (z.e*log (1/z.w))

variable {φ : Momentum → ℝ} {u h₀ ν κ ξ t : ℝ}
    {T : Skein.Input L (Bool × Axial.Label L) (Wave (Space I (Site L)))}
    {Z₁ : Finset (Site L)}
local notation "𝛽" => (z.w/(32*D))
local notation "𝜎" => z.σ
local notation "𝑾" => (8*(D*z.w))
local notation "𝜹" => (2*((8:ℕ):ℝ)*z.u)
local notation "𝜂" => (D*(z.w⁻¹*(12*(2*𝜹))))
local notation "𝔇" => (Tansy.added 𝒳 Z₁ 8 z.w 𝛽 z.α φ T)
local notation "𝑰" => (Hyssop.ideal z.w n φ Y)
local notation "𝓜" => (∑ o, ∑ ζ, ‖fourier (Y o) ζ‖^2)
local notation "𝓙" => (Loam.budget z A 1 𝑻)
local notation "𝓤" => (Flux.outgoing 𝔪 (𝑼+𝔇))
set_option exponentiation.threshold 5000


variable {R : ℝ}
local notation "𝑳" => ((4*n)^2*(𝑉^2/2))
local notation "𝑩₀" => Cotton.localBill 𝜎 (R*z.w)
local notation "𝑭₀" => (((4*n:ℝ):ℂ) • PairLog.triple 𝓤)
local notation "𝑮₀" => (((4*n:ℝ):ℂ) • PairLog.triple (Flux.outgoing 𝔪 (𝑹+𝑰)))
local notation "𝔍" => (Cotton.front a τ)
local notation "𝔔" => (Aloe.pairCost R z.w 𝜎)

variable {β : Transfer.Point → ℝ} {δ₀ τ₀ : ℝ}
    {G : Site L → Site L → Site L → Wave (Space I (Site L))}
local notation "𝓘" => (∑ i, Cumin.ideal z.w β i (Y i))
local notation "𝓐" => (z.w*𝑉^2*(n*𝑉))
local notation "𝖕" => (16*R*z.w)
local notation "𝓑" => Cotton.localBill 𝜎 𝖕
local notation "𝖓" => ((4*n:ℝ):ℂ)
local notation "𝑷₅" => Peony.response L z.w φ β
local notation "𝖆" => (4*Cumin.loss D R δ₀ τ₀)
local notation "𝔈" => Fennel.bill 𝜎

variable {y a₀ J : ℝ}
local notation "𝒃" => (Lotus.score L D z.w β)
local notation "𝒈" => (Peony.gain φ β)
local notation "𝖊" => Offset.error x (p^6) (1/p) (Peony.chart φ β)
local notation "𝖙" => Lotus.tariff D R p a₀ δ₀ τ₀ y 𝒃
local notation "𝖘" => Mallow.side φ D R τ p d ε x 𝒓 a z.w ν 𝜂 δ₀ τ₀

local notation "𝕯" => Mallow.fee φ β D R τ p d ε x 𝒓 a z.w ν 𝜂 δ₀ τ₀ a₀ y r

theorem result (h : Mica.Tune L z η ρ δ H) (s : Mesh L z)
    (hz : Plateau.Window z.s z.p z.ε Z) (hf : Tariff.Supported (2*z.α) z.B z.w f)
    (hA : 0 ≤ A) (hF : Patchwork.Ends (2*z.α) (z.θ/4) A F 𝕊)
    (hM : Patchwork.Data (2*z.α) (z.θ/4) A C z.t 𝕄)
    (ha : 0 ≤ a) (hp : 0 < p) (hp' : p ≤ 1) (hα : 8*z.α ≤ p^6) (hσ : z.σ ≤ p^6*z.w)
    (hB : z.B*z.w ≤ z.totalWidth) (hb : 1/p ≤ z.B)
    (hτ : 0 < τ) (hd : 0 < d) (hn : 0 < n) (he : 0 ≤ ε) (he' : ε ≤ p^6) (hL : 4 ∣ L)
    (hm : |(∑ o, ∑ ζ, ‖fourier (Y o) ζ‖^2)-n*𝑉| ≤ ε*(n*𝑉))
    (hs : Active (z.θ/64) (ε*z.w) Y)
    (hc : ∀ v, Fiber.Far (1/(1/p^6)) (1/p^6) z.w v →
      Lagoon.bill r n 𝑴 V ψ (target z.w) Y v ≤ ε*(n*𝑉))
    (hx : Ribbon.Scale x L (p^6) (1/p) z.w) (ht : z.θ/64 ≤ x^360)
    (hφ : LZ.Profile φ) (hD : Offset.Tame D φ) (hDx : 4*D ≤ 1/x)
    (hβ : 3*𝜎 < 𝛽) (hw : 𝑾 ≤ z.α/4)
    (hl : 4*D*Sage.slide D ε x ≤ 1)
    (hx' : 4*x^350 ≤ 1/8) (hu : 𝑾+𝜹 ≤ 1/4)
    (hr : 2*D*(2*𝛽+𝜹+ε*z.w+4*x^350*(4*(D*z.w))) ≤ z.w)
    (ha' : z.θ/64+𝑾+𝜹 ≤ z.α/2)
    (hν : 0 ≤ ν) (hi : Tansy.discrepancy n 𝒳 Z₁ 8 T Y ≤ ν*(n*𝑉))
    (hb₀ : Dill.Tame D β) (hR : 64*D ≤ R) (hc₀ : 4*D ≤ 1/p)
    (hp₀ : p^6 ≤ 1/(2*D)) (hσ₀ : 3*𝜎 < p^6*z.w) (he₀ : ε ≤ 1/(16*D))
    (hr₀ : 2*D*(z.w/(8*D)+z.w/(16*D)+4*x^350*(4*(D*z.w))) ≤ z.w)
    (hg : ∀ k u v, G k u v ≠ 0 → 𝜎^2 ≤ PairLog.sumSq k u v ∧ Cotton.strip 𝖕 k u)
    (hj : Cotton.separate G)
    (hg' : 𝔈 (𝖓 • G-𝓘) ≤ 𝖆*𝓐)
    (ha₀ : Transfer.Admissible β) (hr₁ : 0 ≤ r) (hJ : J ≤ 𝖙 * 𝑯₁)
    (h₀ : rate D R a τ p η ≤ κ) (hs₁ : 𝕯 ≤ limit φ β + κ) :
    PairLog.weighted a 𝜎 (G+𝓤) + r*J ≤
      Clove.price z a η κ A * Relay.energy r V ψ + (limit φ β + κ)*𝑯₁ := by
  have h₁ := Mallow.price h s hz hf hA hF hM ha hp hp' hα hσ hB hb hτ hd hn he he' hL hm hs hc hx ht hφ hD hDx hβ hw hl hx' hu hr ha' hν hi hb₀ hR hc₀ hp₀ hσ₀ he₀ hr₀ hg hj hg'
  have h₂ := Clove.truncated (T:=𝑻) h s hz hf hA hF hM ha hp hp'
    (by linarith only [hα,s.grid.angle]) hσ
  have h₃ : 0 ≤ Loam.budget z A 1 𝑻 := by
    have he := s.positive
    have he' := s.eps
    have hw := s.width
    rw [Clove.budget_eq,Relay.energy]
    positivity
  have h₄ : 𝑷₅/8 + r*𝖙 ≤ (𝒈+𝖊)/8 + drift D R p a₀ δ₀ τ₀ y r :=
    Mallow.join s hp hp' hα hL hx hD hw hb₀ hc₀ hp₀ hφ ha₀
  have h₅ : 𝖘 + 𝑷₅/8 + r*𝖙 ≤ limit φ β + κ := by
    unfold fee at hs₁
    linarith only [h₄,hs₁]
  have hw := s.width
  have hv := volume_pos L
  refine (add_le_add h₁ (mul_le_mul_of_nonneg_left hJ hr₁)).trans ?_
  rw [←mul_assoc r _ 𝑯₁,add_assoc _ (_*𝑯₁) _,←add_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right h₅ (by positivity))
  refine (add_le_add (mul_le_mul_of_nonneg_right (add_le_add le_rfl h₀) h₃) h₂).trans_eq ?_
  rw [Clove.budget_eq,Clove.price]
  ring

end Mallow
end Moat
