module

public import Moat.HempThird
public import Moat.AloeResult
public import Moat.FurrowIdentity

/-! # The signed response, the model norm and the third leg on the physical mesh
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

theorem masks (s : Mesh L z) (hD : 0 < D)
    (hβ : 3*𝜎 < 𝛽) (hσ₀ : 3*𝜎 < p^6*z.w) :
    ∀ k u, z.w/(8*D) ≤ height k ∨ p^6*z.w ≤ height k →
      z.w/(8*D) ≤ height u ∨ p^6*z.w ≤ height u → 𝔪 k u = -1 := by
  have h : ∀ k : Site L, z.w/(8*D) ≤ height k ∨ p^6*z.w ≤ height k → 𝝃 k = 1 := by
    intro k hk
    by_contra ha
    have hh := Furrow.escape_live s ha
    rcases hk with hk|hk
    · exact hβ.not_ge ((div_le_div_of_nonneg_left s.width.le (by positivity)
        (by linarith only [hD] : 8*D ≤ 32*D)).trans (hk.trans hh))
    exact hσ₀.not_ge (hk.trans hh)
  intro k u hk hu
  simp only [h k hk,h u hu,mul_one]

omit [Fintype I] in
theorem model (s : Mesh L z) (hp' : p ≤ 1) (hα : 8*z.α ≤ p^6)
    (hn : 0 < n) (he : 0 ≤ ε) (he' : ε ≤ p^6) (hL : 4 ∣ L)
    (hm : |𝓜-n*𝑉| ≤ ε*(n*𝑉))
    (hs : Active (z.θ/64) (ε*z.w) Y)
    (hx : Ribbon.Scale x L (p^6) (1/p) z.w) (ht : z.θ/64 ≤ x^360)
    (hD : Offset.Tame D φ)
    (hβ : 3*𝜎 < 𝛽) (hw : 𝑾 ≤ z.α/4)
    (hl : 4*D*Sage.slide D ε x ≤ 1)
    (ha' : z.θ/64+𝑾+𝜹 ≤ z.α/2)
    (hb₀ : Dill.Tame D β) (hR : 64*D ≤ R) (hc₀ : 4*D ≤ 1/p)
    (hp₀ : p^6 ≤ 1/(2*D)) (hσ₀ : 3*𝜎 < p^6*z.w) (he₀ : ε ≤ 1/(16*D))
    (hr₀ : 2*D*(z.w/(8*D)+z.w/(16*D)+4*x^350*(4*(D*z.w))) ≤ z.w) :
    Poppy.cost 𝜎 𝓘 𝑮₀ ≤ (𝑷₅ + Poppy.loss D ε x)*𝓐 ∧
    𝔈 𝓘 ≤ Hemp.constant D*𝓐 ∧
    ∀ k u v, 𝓘 k u v ≠ 0 → Cotton.strip 𝖕 k u ∧ height v ≤ 𝖕 := by
  have hp : p^6 ≤ 1 := pow_le_one₀ (by
    by_contra! h
    exact (by linarith only [hc₀,hb₀.one] : 0 < 1/p).not_ge
      (div_nonpos_of_nonneg_of_nonpos (by norm_num) h.le)) hp'
  have hw₀ := s.width
  have hd := hb₀.pos
  have h₁ : z.w ≤ D*z.w := le_mul_of_one_le_left hw₀.le hb₀.one
  have hh : 2*(24*D*z.w) ≤ 1/2 := by linarith only [hp,hα,hw]
  have h₂ : D*z.w ≤ 1 := by linarith only [hh]
  have h₃ : ε*z.w ≤ z.w/(16*D) := by
    convert mul_le_mul_of_nonneg_right he₀ hw₀.le using 1
    ring
  have h₄ := he'.trans hp
  have h₅ := s.large.trans (mul_le_mul_of_nonneg_right
    (by linarith only [h₁,s.inner,hw₀] : 𝜎 ≤ 2*D*z.w) (Nat.cast_nonneg L))
  refine ⟨Poppy.model_bound hL hx hb₀ hc₀ hp₀ h₂ ht h₃ hr₀ hs hD ?_ ?_ hn ?_
    (masks s hd hβ hσ₀) he h₄ hl s.narrow.le ?_ hh h₅ hm, Hemp.ideal hb₀ hw₀ hh h₅ ?_,
    Hemp.strip hL hx hb₀ hc₀ hp₀ h₂ ht h₃ hr₀ hs hR⟩
  · linarith only [h₁,hh]
  · have hu := s.move
    linarith only [h₁,hw₀,hu,hp,hα,ha']
  · have hu := s.move
    linarith only [hw,hα,ha',hu,s.grid.angle]
  · have hi := (lt_div_iff₀ (by positivity : (0:ℝ) < 32*D)).mp hβ
    linarith only [hi,mul_pos hd s.narrow]
  linarith only [(abs_le.mp hm).2, mul_le_mul_of_nonneg_right h₄
    (mul_pos hn (volume_pos L)).le]

end Mallow
end Moat
