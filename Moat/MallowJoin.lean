module

public import Moat.MallowScale
public import Moat.PeonyResult

/-! # Combining the trimer change and quartet price with the same fiber measure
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

def drift (D R p a₀ δ₀ τ₀ y r : ℝ) :=
  (|r*(1+δ₀)*Lotus.factor τ₀-1| *(Lotus.area D*D^3) +
    r*(2*Lotus.loss D R p a₀ δ₀ τ₀ y))/32

def limit (φ : Momentum → ℝ) (β : Transfer.Point → ℝ) :=
  (LZ.B₁+Transfer.charge φ β)/4

def fee (φ : Momentum → ℝ) (β : Transfer.Point → ℝ)
    (D R τ p d ε x h a w ν μ δ₀ τ₀ a₀ y r : ℝ) :=
  side φ D R τ p d ε x h a w ν μ δ₀ τ₀ +
  (Peony.gain φ β+Offset.error x (p^6) (1/p) (Peony.chart φ β))/8 +
  drift D R p a₀ δ₀ τ₀ y r

theorem payment {D R p a₀ δ₀ τ₀ y b r g m e : ℝ} (hb : 0 ≤ b)
    (hm : b ≤ Lotus.area D*D^3) (he : |m + b/4 - g| ≤ e) :
    m/8 + r*Lotus.tariff D R p a₀ δ₀ τ₀ y b ≤
      (g+e)/8 + drift D R p a₀ δ₀ τ₀ y r := by
  have hi := (mul_le_mul_of_nonneg_right
    (le_abs_self (r*(1+δ₀)*Lotus.factor τ₀-1)) hb).trans
      (mul_le_mul_of_nonneg_left hm (abs_nonneg _))
  unfold drift Lotus.tariff
  linarith only [hi,(abs_le.mp he).2]

omit [Fintype I] in
theorem weighted_mono (ha : a ≤ a₀)
    (B : Site L → Site L → Site L → Site L → Wave (Space I (Site L))) (σ : ℝ) :
    Ginkgo.weightedSum a σ B ≤ Ginkgo.weightedSum a₀ σ B := by
  unfold Ginkgo.weightedSum Ginkgo.total
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => sum_le_sum fun u _ =>
    sum_le_sum fun l _ => sum_le_sum fun v _ => ?_) (by norm_num)
  exact mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right ha (sq_nonneg _))) (sq_nonneg _)

theorem join (s : Mesh L z) (hp : 0 < p) (hp' : p ≤ 1) (hα : 8*z.α ≤ p^6)
    (hL : 4 ∣ L) (hx : Ribbon.Scale x L (p^6) (1/p) z.w)
    (hD : Offset.Tame D φ) (hw : 𝑾 ≤ z.α/4)
    (hb₀ : Dill.Tame D β) (hc₀ : 4*D ≤ 1/p) (hp₀ : p^6 ≤ 1/(2*D))
    (hφ : LZ.Profile φ) (hβ : Transfer.Admissible β) :
    𝑷₅/8 + r*𝖙 ≤ (𝒈+𝖊)/8 + drift D R p a₀ δ₀ τ₀ y r := by
  have hw₀ := s.width
  have h₁ : z.w ≤ D*z.w := le_mul_of_one_le_left hw₀.le hb₀.one
  have hh : 2*(24*D*z.w) ≤ 1/2 := by
    linarith only [pow_le_one₀ hp.le hp' (n:=6),hα,hw]
  have h₅ := s.large.trans (mul_le_mul_of_nonneg_right
    (by linarith only [h₁,s.inner,hw₀] : 𝜎 ≤ 2*D*z.w) (Nat.cast_nonneg L))
  exact payment (Lotus.score_nonneg hb₀.pos hw₀ L β) (Peony.score_max hb₀ hw₀ hh h₅)
    (Peony.result hL hx hD hb₀ hφ hβ hc₀ hp₀)

end Mallow
end Moat
