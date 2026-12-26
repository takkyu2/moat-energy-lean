module

public import Moat.AniseWeight
public import Moat.TansyKinetic
public import Moat.FurrowIdentity
public import Moat.CoralTilt

/-! # Angular separation makes the two mixed masks exactly one
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Anise
open Moat.Shear Moat.Chords Moat.PairLog
variable {L : ℕ} [NeZero L] {k l v q P ζ : Site L}
    {r w a σ t τ e δ α β R C D : ℝ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U V W : Site L → Site L → E} {F G : Site L → Site L → Site L → E}
    {m : Site L → Site L → ℝ}
local notation "𝑉" => volume L
local notation "𝑐" => (2/𝑉^2)
local notation "𝕆" => Flux.outgoing m

open Moat.Quill
variable {z : Size}
local notation "𝜎" => z.σ
local notation "𝜃" => z.θ
local notation "𝛏" => Vane.escape (Cloud.part L z.u) 8 𝜃 (2*𝜎)
local notation "𝔪" => (fun k p : Site L => -(𝛏 k*𝛏 p))
local notation "𝒳" => (Cloud.part L z.u)
local notation "𝑩" => z.w/(32*C)
local notation "𝑼" => z.α
local notation "𝒲" => (8*(C*z.w))
local notation "𝜹" => (2*((8:ℕ):ℝ)*z.u)

theorem away (s : Mesh L z) (hk : ∀ o, 𝑼 ≤ jac o k) : 𝛏 k = 1 := by
  unfold Vane.escape
  rw [sub_eq_self]
  by_contra hn
  obtain ⟨o,ho⟩ := (Vane.tip_live s.small s.tip hn).2
  have ht := s.margin
  unfold Size.gapLimit at ht
  have hu := mul_le_mul_of_nonneg_right s.unit s.grid.angle.le
  linarith only [ho,hk o,ht,hu,s.high,s.concentration,s.grid.angle]

theorem both (s : Mesh L z) (hw : 𝒲 ≤ 𝑼/4) (hb : 3*𝜎 < 𝑩)
    (hd : gap (k+l) 0 ≤ 𝒲) (hv : 𝑩 ≤ height v) (hk : ∀ o, 2*𝑼 ≤ jac o k) :
    𝛏 k = 1 ∧ 𝛏 l = 1 ∧ 𝛏 v = 1 := by
  refine ⟨away s (fun o => by linarith only [hk o,s.grid.angle]),away s ?_,
    Classical.byContradiction fun hn => hb.not_ge (hv.trans (Furrow.escape_live s hn))⟩
  intro o
  have hg := gap_shift (k+l) 0 (-k)
  rw [show k+l+ -k = l by abel,zero_add] at hg
  have hh := (abs_le.mp (Coral.slide o l (-k))).1
  rw [Sill.jac_neg] at hh
  linarith only [hh,hg,hk o,hd,hw,s.grid.angle]

variable {Z : Finset (Site L)} {φ : Momentum → ℝ}
    {T : Skein.Input L (Bool × Axial.Label L) E}
local notation "𝔇" => (Tansy.added 𝒳 Z 8 z.w 𝑩 𝑼 φ T)

theorem weighted (s : Mesh L z) (hd : Offset.Tame C φ) (ha : 0 ≤ a)
    (hw : 𝒲 ≤ 𝑼/4) (hb : 3*𝜎 < 𝑩)
    (hu : ∀ P v, U P v ≠ 0 → ∀ o, 2*𝑼 ≤ jac o v)
    (hk : ∀ k l v, Flux.outgoing 𝔪 U k l v ≠ 0 → 𝜎^2 ≤ sumSq k l v) :
    PairLog.weighted a 𝜎 (Flux.outgoing 𝔪 (U+𝔇)) ≤
      PairLog.weighted 0 𝜎 (Flux.outgoing 𝔪 U) + contact (3*a) U +
      Lime.diagonal 𝜎 𝔇 + 4*signed 𝜎 𝔇 U +
      2*Lime.exchange 𝜎 𝔇 𝔇 + contact (3*a) 𝔇 := by
  refine price s.narrow ha Quill.mask_one hk ?_ ?_
  · intro P v hv
    by_contra hn
    obtain ⟨o,ho⟩ := (Tansy.live s hd (by linarith only [hb,s.narrow])
      (by linarith only [hw,s.angle]) hv).2.2
    linarith only [hu P v hn o,ho,s.grid.angle]
  intro k l v hv hn
  obtain ⟨hp,hq,-⟩ := Tansy.live s hd (by linarith only [hb,s.narrow])
    (by linarith only [hw,s.angle]) hv
  obtain ⟨h₁,h₂,h₃⟩ := both s hw hb hp hq (hu _ _ hn)
  simp [h₁,h₂,h₃]

end Anise
end Moat
