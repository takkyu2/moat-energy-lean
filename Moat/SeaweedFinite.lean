module

public import Moat.SeaweedLower
public import Moat.GorseFinite
public import Moat.SpruceResult

/-! # The high-frequency test paid by the physical defect form
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Seaweed

open Moat.Myrtle Moat.Shear Moat.EdgeMask
open Moat.Laurel Moat.Ruler
open Moat.Quill Moat.Chords Moat.Spectral Moat.Cloud Moat.Pane Moat.Aperture
variable {L N : ℕ} {x y θ p : ℝ}
local notation "𝒛" => sizes L x y θ p
local notation "𝒔" => (x^800*y^(1000000000:ℤ))
local notation "𝒗" => (p+16*𝒔)
local notation "𝑽" => volume L
local notation "𝒁" => pieces L 𝒔
local notation "𝒆" => (y^(-8:ℤ))
local notation "𝒘" => (x^800/y)
local notation "𝛂" => (y^(-100000:ℤ))
local notation "𝒅" => (x^400*y^(-1000:ℤ))
local notation "𝛔" => (x^800*y^(-2000000000:ℤ))
local notation "𝒖" => (x^800*y^(-2500000000:ℤ))
local notation "𝒃" => (y^(10000000:ℤ))
local notation "𝒕" => (x^1200*y^(400:ℤ))
local notation "𝜈" => (2*x^800)
local notation "𝒎" => (2*x^1200)
local notation "𝒏" => x^1600
set_option exponentiation.threshold 6000

local notation "𝑱" => ⌈y^4⌉₊
local notation "𝒂" => (𝒃*𝒘/4)
local notation "𝝉" => (16*𝒖)
local notation "𝑨" => (x^400*y^(200:ℤ))
local notation "𝑹" => (𝒏*𝑽)
set_option maxHeartbeats 600000
local notation "𝒓" => (1+𝒆)
local notation "𝒄" => (𝒏*y^(-20:ℤ))
local notation "𝒂₀" => (𝒏*y^(-32:ℤ))
local notation "𝒃₁" => (y^(-100:ℤ))
local notation "𝜷" => (y^(20:ℤ))
local notation "𝜷₀" => (y^(24:ℤ))
local notation "𝑩" => (y^(100:ℤ))
local notation "𝒘₁" => (x^800*y^(-3000:ℤ))
local notation "𝑫" => (y^(-10000:ℤ)/x^400)
local notation "𝑮" => (y^(200:ℤ))
local notation "𝑲" => (y^(10:ℤ))
local notation "𝑰" => Fin 9
local notation "𝑭" => Mirror.fee 𝑰 𝒓
local notation "𝒕₁" => (y^(-300000:ℤ))
local notation "𝛅" => (x^1601+x^4000/𝒕^2)
local notation "𝒇" => (64/(𝒖*L))
local notation "𝒉" => (y^(-50000000000:ℤ))
local notation "𝒃₀" => (𝒘*y^(10:ℤ))
variable {a : ℝ}
local notation "𝛈" => (y^(-50000000:ℤ))
local notation "𝑰₁" => Contour.phaseI
local notation "𝑳" => (Mica.leading 𝛈/𝒘)
local notation "𝒀" => (𝒓^3*(Mica.price a 𝒘 𝛈*𝒘))
local notation "𝑯" => (2*𝛂)
local notation "𝑾" => (2*(𝒃*𝒘))
local notation "𝑷" => ((3*𝒆)^2)
local notation "𝑭₂" => Furrow.direct L N 𝒛 𝒓 𝑷 𝑳
local notation "𝑵" => Vane.normLow 𝑯 𝒘
local notation "𝑴" => Vane.normHigh 8 𝑯 𝒘 𝑾
local notation "𝚻" => Quill.tails a 𝒓 𝒉 𝒏 (Quill.directCost 𝒛)
    (Quill.returnCost 𝒛 𝒓) (𝑭/2)
local notation "𝒆₁" => Quill.extra a 𝒓 𝒉 (Quill.returnCost 𝒛 𝒓)
local notation "𝒇₁" => ((102*𝒇*L)^2)
local notation "𝑲₀" => (𝑰₁/2+buffer a/y^2)
local notation "𝒦" => (𝑲₀/𝒘)
variable [NeZero L] {ψ : Wave (Site L)} {s : Base L x y}
local notation "𝑽₀" => ((1+10*𝒆)/2*𝑽)
local notation "𝑪" => Truncated.cost a ψ
variable {K M₁ P₀ : ℝ}
local notation "𝑭₀" => (√(K*𝑽₀+𝒆/𝒘*𝑽 + 𝒓^2*M₁)*√𝑪)
local notation "𝜀" => (32*𝒆+y^(-4:ℤ))

variable {n : ℕ}
local notation "𝔘" => primary s θ p n
local notation "𝔙" => rear s θ p n
local notation "𝑼" => Stem.input 𝒓 𝔘 ψ
local notation "𝔜" => total s θ p n ψ
local notation "𝔏" => loss s θ p n ψ
local notation "𝔓₀" => (profile L x y)
local notation "𝓟" => Axial.clip (pieces L 𝒗) θ 𝒕

local notation "𝑻" => Flux.incoming 𝒓 𝔙 ψ
local notation "𝑺" => Facet.tips L x
local notation "𝑯₁" => Aegis.main 𝑰 𝒓 𝑺
local notation "𝑯₂" => Aegis.main 𝑰 𝒓 (∅ : Finset (Site L))
local notation "𝒍" => (y^(1000000000000:ℤ))
local notation "𝒎₁" => (x^12)
local notation "𝑾₁" => trim 𝒇 𝒍 𝒎₁ 𝑯₁ 𝑯₂ 𝑻
local notation "𝒗₁" => (𝑽/𝒏)
local notation "𝝐" => (y^(-1000000000000:ℤ))
set_option maxHeartbeats 1600000


variable {C : ℝ}
local notation "𝑫₀" => (Quill.returnCost 𝒛 𝒓+Tansy.major 𝒛 C)
local notation "𝑫₁" => (Tansy.minor 𝒛 C)
local notation "𝚺" => Quill.tails a 𝒓 𝒉 𝒏 (Quill.directCost 𝒛) 𝑫₀ (𝑭/2)
local notation "𝓔" => Quill.extra a 𝒓 𝒉 𝑫₀


variable {φ : Momentum → ℝ}

variable {R : ℝ}
local notation "𝑫₂" => (2*(y*𝒘+𝑫₀))
local notation "𝓜" => (y*(𝒘/𝒏))
local notation "𝓡" => (64*(𝒇₁*(x^1601*𝑽)))
local notation "𝒰" => (2*𝓡)
local notation "𝒱" => (1/𝒏*𝓡+(2+2*(𝑭/2)^2)/𝒏*𝓡)
local notation "𝒳" => (20000*R*𝒗₁+(𝒗₁+𝒗₁))
local notation "𝒴" => (40000*R*𝒗₁/𝒍^2+(𝒱+𝝐*𝒗₁))
local notation "𝓩" => (4*𝑽/𝒍^2)
set_option maxHeartbeats 4200000

local notation "𝓑" => Gorse.budget a 𝒉 (Quill.directCost 𝒛) 𝑫₂ 𝓜 𝒰 𝒳 𝒴 (2*𝑽) 𝓩

open Moat.Mirror
variable {I J : Type} [Fintype I] [Fintype J]
    {T : Skein.Input L I (Wave (Space (Fin 9) (Site L)))}
    {Q : Skein.Input L J (Wave (Space (Fin 9) (Site L)))}
local notation "𝔛" => (Azalea.append T (Azalea.append 𝑻 𝑾₁))
local notation "𝓗" => (Verbena.lossFactor a*Verbena.remainder 𝒉 𝒇
  (Quill.directCost 𝒛) 𝑫₂ 𝓜 𝑯₁ 𝑼 𝔛 Q)

variable {δ p₀ ξ : ℝ} {β : Transfer.Point → ℝ}
local notation "𝔇" => (Oat.correction s θ p n ψ C R δ β)
local notation "𝓙" => (Hemp.send 𝒓 (0:𝑰) 𝑺 𝔇)
local notation "𝓟₁" => (Floret.main C φ 𝑾₁ 𝒓 𝒛 (pieces L 𝒗) (pieces L (𝒔/16)) 𝒁 𝔙 ψ)
local notation "𝚾" => (Ginkgo.send (fun _ _ => 1) 𝔇)
local notation "𝔓" => (PairLog.weighted a 𝛔 (𝓙+𝓟₁) + 𝒓*Ginkgo.weightedSum a 𝛔 𝚾)
local notation "𝑺₀" => Ribbon.Scale x L (p₀^6) (1/p₀) 𝒘
local notation "𝑷₁" => Clove.price 𝒛 a 𝛈 ξ 𝒓
local notation "𝑴₁" => ((Mallow.limit φ β+ξ)*(𝒘/𝒏*𝑽))
set_option maxHeartbeats 7200000

variable {A : Skein.Symbol L I} {G : Verbena.Symbol L J}

variable {b₁₅ A₁₅ G₁₅ J₁₅ : ℝ} {D₁₅ : Site L → Wave (Site L)}
local notation "𝓥₁" => Bramble.bare 𝒛 (pieces L 𝒗) (pieces L (𝒔/16)) 𝒁 𝑻
local notation "𝓥₂" => Seaweed.added 𝒛 (pieces L 𝒗) C φ 𝑾₁
local notation "𝓕₁" => (√(Seaweed.mark 𝒓 b₁₅ A₁₅ G₁₅ (𝒃*𝒘) J₁₅ (𝒆/𝒘*𝑽)
    (K*𝑽₀+𝒆/𝒘*𝑽 + 𝒓^2*M₁))*√(Nettle.expense b₁₅ ψ D₁₅))

theorem finish {r b A G t J X Y K M L V C D E : ℝ}
    (hb : 0 < b) (hX : X ≤ Y) (he : √L*√C+D ≤ E) :
    price r b A G t J X (K+M+X) L V C + D ≤ √(mark r b A G t J Y (K+Y+M))*√V+E := by
  have h := mul_le_mul_of_nonneg_right (sqrt_le_sqrt
    (grow (r:=r) (A:=A) (G:=G) (t:=t) (J:=J) hb hX
      (show K+M+X ≤ K+Y+M by linarith only [hX]))) (sqrt_nonneg V)
  unfold price
  linarith only [h,he]

theorem finite (c : Choice s θ p) (hn : n ≤ 𝑱)
    (pg : Thicket.Grid θ (3*𝛂) n) (pw : Plateau.Window 𝒔 p 𝒆 𝒁)
    (hφ : Offset.Tame C φ) (hs : spans y C)
    (ha : 0 ≤ a) (hy : ample a y) (hl : -log x ≤ y^2) (hk₀ : 0 ≤ K)
    (h₁ : 𝒓*((1+a*(𝒃*𝒘)^2)*𝑳) ≤ K)
    (h₂ : 𝒓^2*P₀ ≤ K*𝒏) (h₃ : 𝔓 ≤ P₀*Relay.energy 𝒓 𝔙 ψ+M₁)
    (q : Particles s N) (hψ : State .hard N ψ) (he : Moat.kinetic ψ ≤ x^4000*𝑽)
    (hc₁₁ : Rowan.Clear 𝑺 𝔇) (hs₁₁ : ∀ k u p, 𝔇 k u p ≠ 0 → 𝛔^2 ≤ height u^2)
    (hg₁₁ : Skein.Off 𝑺 (Ginkgo.transport 𝒓 (0:𝑰) (Rowan.low 𝑺) 𝔇))
    (hJ₁₁ : Skein.Wide 𝒇 (y*𝒘) 8 A) (hG₁₁ : Verbena.Wide 𝒇 𝓜 12 G)
    (hT₁₁ : Skein.build A T = Skein.bulk (PairLog.coefficient 𝛔 𝓙))
    (hg₂₂ : Verbena.build G Q = Verbena.bulk (Ginkgo.coeff 𝛔 𝚾))
    (hb₁₅ : 0 < b₁₅) (h₁₅ : Seaweed.fit 𝒓 𝛔 𝑺 D₁₅ 𝓥₁ A₁₅ G₁₅)
    (h₂₅ : Seaweed.excess 𝒓 𝛔 (𝓙+𝓥₂) 𝚾 ≤ J₁₅)
    (h₄ : 𝓗 ≤ 𝒆/𝒘*𝑽) :
    𝑹/2 ≤ 𝓕₁+𝜀*𝑹 := by
  obtain ⟨j₀,hj₀,reg⟩ := c.meadow q hl
  obtain ⟨j,k,h,hj,hj',hk,hk',hm,hu,w,ht⟩ := s.align hl
  have hb₀ := ((s.C 2).mul s.floor).le (s.width.div ((s.C 32).mul (s.fixed hs)))
  have hu₀ := (s.C 8).mul ((s.fixed hs).mul s.width)
  have hbase := Seaweed.lower (b₁₅:=b₁₅) (A₁₅:=A₁₅) (G₁₅:=G₁₅) (J₁₅:=J₁₅) (D₁₅:=D₁₅)
    (P₁:=𝔇) (J₀:=A) (G₁₁:=G) (T₀:=T) (Q₁:=Q) (M₁₁:=𝓜) (b₁₁:=y*𝒘)
    (C₁:=C) (T₁:=𝑾₁) (φ:=φ) (h₀:=s.density.pos) (hc:=s.level.pos) (ha₀:=s.private_mass.pos)
    (ψ:=ψ) (N:=N) (z:=𝒛) (v:=𝒗) (Y:=pieces L (𝒔/16))
    (R:=x^800*y^(1000000090:ℤ)) (w:=𝒘₁) (A:=𝑨) (β:=𝜷) (β₀:=𝜷₀)
    (t:=𝒕₁) (t₀:=𝒕) (a:=a) (a₀:=𝒂₀) (g₀:=𝒏) (b:=𝒃₁) (b₀:=𝒃₀) (c:=𝒄)
    (r:=𝒓) (ε:=𝒆) (η:=𝛈) (ρ:=y^(-600000000:ℤ)) (Δ:=y^(-610000000:ℤ))
    (H₀:=y^(11000000:ℤ)) (B:=𝑩) (x:=x) (κ:=𝑩) (h:=𝒉) (h':=h) (K:=K) (P₀:=P₀) (M₁:=M₁)
    (τ:=𝝉) (E:=𝜈) (j₁:=j) (n₀:=k) (m₁:=𝑱) (j:=𝑱) (j₀:=j₀)
    (E₁:=y^(-10:ℤ)) (R₁:=x^800*y^(1000000010:ℤ)) (y:=y^(-3100000000:ℤ))
    (m:=𝒎) (ν:=𝜈) (D₁:=𝑫) (G₁:=𝑮) (K₁:=𝑲) (J₁:=y^5) (n:=n)
  rw [reduce_angle] at hbase
  have hb := hbase (c.mesh hl) (c.frames pw) le_rfl (c.span.le (s.unit.div (s.C 1600)))
    s.stretch (by linarith only [s.eps_le]) s.tiny_cap s.cap.pos (s.unit.le (s.cap.mul s.box_bound))
    (((s.C 20).mul s.delta).le c.tilt) c.mass (s.tune θ p)
    hψ s.xpos s.tiny s.sub q.high_count he rfl rfl q.above
    s.eps s.eps_le s.weight.pos s.local_weight.pos c.mirror_loss c.escort_loss
    q.high s.main_budget ha (zero_lt_one.trans_le s.log_width) s.window_fee.pos.le
    (s.price_broad hy hl) s.damp.pos s.remote.pos (s.remote.le s.unit)
    hk₀ h₁ h₂ hφ (c.angle.le (s.unit.div (s.C 16))) (s.floor.le (c.angle.pow 2))
    (lt_of_lt_of_le (show 𝛔 < 2*𝛔 by linarith only [s.floor.pos]) hb₀)
    (hu₀.le (s.unit.div (s.C 2)))
    hc₁₁ hs₁₁ hg₁₁ hJ₁₁ hG₁₁ hT₁₁ hg₂₂ h₃ hb₁₅ h₁₅ h₂₅
    w (s.inner_radius.le s.floor) ((s.C 12).le s.extent) (s.unit.le s.ratio)
    (s.radial.le s.radius_bound) (s.radius_bound.le ((s.ratio.pow 2).mul s.radial))
    (s.radial.le (s.unit.div (s.C 100))) s.population.pos.le (q.bound_of_start hm he)
    c.card s.ratio.pos.le (s.level.le (s.tolerance.mul s.density)) c.private_bound c.total_bound
    (s.tip_loss.le (s.tolerance.mul s.density)) s.private_loss s.penalty
    s.multiplier.pos (he.trans q.energy_count) (s.height hl) pg (c.bands hl)
    (((s.C 100).mul c.span).le ((s.C 8).mul c.tilt)) (c.scales hy hl) q.nu_count
    (s.improved.le s.unit) hj₀ reg (((s.C 64).mul s.collar).le (s.unit.div (s.C 1000)))
    (q.number.le (s.target.mul s.volume_bound)) (s.population.le s.unit)
    q.low
  have hf := (Elm.half (n:=n) c pw ha hy hs hl q hψ he).2
  exact Elm.close hb (finish hb₁₅ h₄ hf) (q.radial_error hy hj hj' hk hk' hm hu w ht he)
    (c.total_error hn) rfl

end Seaweed
end Moat
