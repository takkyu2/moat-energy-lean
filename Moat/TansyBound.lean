module

public import Moat.TansyFour

/-! # The four components have the required difference bounds with a tip gain
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tansy
open Moat.Chords Moat.Shear Moat.Tray Moat.Pane Moat.Axial
variable {L : ℕ} [NeZero L] {n : ℕ} {I : Type} [Fintype I]
    {k p q P ζ j : Site L} {o i : Bool} {X Z : Finset (Site L)}
    {t d r C u v R w σ θ e : ℝ} {φ : Momentum → ℝ}
local notation "𝑱" => Bool × Label L
local notation "𝜇" => distribution X n
local notation "𝛥" => (2*(n:ℝ)*u)

open Contour LZ Tiles


open Moat.Balsa
local notation "𝑺" => Duet.tip L
local notation "𝑹" => Balsa.spin L o i
variable {x α B : ℝ}

local notation "𝒇" => displacement X n w φ
local notation "𝒎" => mask X n σ
local notation "𝜂" => (C*(w⁻¹*(12*(2*𝛥))))
set_option exponentiation.threshold 5000

variable {a : ℝ}

open Moat.Skein
variable {A : Bool → Bool → Site L → Site L → (Bool × Axial.Label L) → ℝ}
    {m : Site L → Site L → ℝ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : Skein.Input L (Bool × Axial.Label L) E}
local notation "𝕏" => screen X n σ a

open Moat.Quill Moat.Spectral
variable {z : Size}
local notation "𝜎" => z.σ
local notation "𝜃" => z.θ
local notation "𝛏" => Vane.escape (Cloud.part L z.u) 8 𝜃 (2*𝜎)
local notation "𝖒" => (fun k p => 𝛏 k*𝛏 p)
local notation "𝖓" => (fun k p => 1-𝛏 k*𝛏 p)
local notation "𝕊" => (edges L (16*z.δ^2) z.h₀)
local notation "𝒳" => (Cloud.part L z.u)
local notation "𝑩" => z.w/(32*C)
local notation "𝑼" => z.α
local notation "𝒲" => (8*(C*z.w))
local notation "𝑭" => (coeff 𝒳 Z 8 z.w 𝑩 𝑼 φ)
local notation "𝑴" => (mergeRows 𝑭)
local notation "𝔇" => (added 𝒳 Z 8 z.w 𝑩 𝑼 φ T)
local notation "𝜹" => (2*((8:ℕ):ℝ)*z.u)


def major (z : Size) (C : ℝ) := 16*Briar.full z (C^2) 1 (8*(C*z.w))
def minor (z : Size) (C : ℝ) := 16*Briar.rest z (C^2) 1 (8*(C*z.w))

theorem inside (s : Mesh L z) : 𝜹 ≤ 𝑼/2 := by
  have hh := mul_le_mul_of_nonneg_right s.angle s.grid.angle.le
  refine s.shift.trans ?_
  rw [mul_assoc,←sq,one_mul] at hh
  have ht := s.wide
  have hr := s.remote
  norm_num at hr
  linarith only [ht,hr,hh,s.narrow]

theorem bounds (s : Mesh L z) (hZ : Frame r Z) (hd : Offset.Tame C φ)
    (hθ : 𝜃 ≤ 1/16) (hσ : 𝜎 ≤ 𝜃^2)
    (hb : 𝜎 < 𝑩) (hw : 𝒲 ≤ 1/2) :
    Regular z.d (major z C) 8 (Flux.matrix 𝜎 𝖒 𝑴) ∧
    Regular z.d (minor z C) 8 (Flux.matrix 𝜎 𝖓 𝑴) := by
  have hc := zero_lt_one.trans_le hd.one
  have h₁ : z.w ≤ C*z.w := le_mul_of_one_le_left s.width.le hd.one
  have h₂ : 1 ≤ 𝒲*L := s.fine.trans (mul_le_mul_of_nonneg_right
    (by linarith only [h₁,s.width]) (Nat.cast_nonneg _))
  have hu : z.u ≤ 1 := by linarith only [s.top]
  have hs (o i : Bool) (P : Site L) (hP : displacement 𝒳 8 z.w φ o i P ≠ 0) :
      gap P 0+4*((8:ℕ):ℝ)*Atlas.step L ≤ 𝒲 := by
    have hr := support s.width hd (by linarith only [hw]) s.ready s.small hP
    have hx := s.path
    have hf := s.shift
    norm_num at hr hx hf ⊢
    linarith only [hr,hx,hf,h₁,s.inner,s.narrow]
  have hn (o i : Bool) (q : Site L) (hq : screen 𝒳 8 𝑩 𝑼 o i q ≠ 0) :
      𝜎^2 ≤ height q^2 := by
    have he := s.shift
    have hh := inside s
    exact pow_le_pow_left₀ s.narrow.le
      (hb.le.trans (screen_live s.small (he.trans hb.le) hh hq).1) _
  have hr : 0 < 𝒲 := by have := s.width; positivity
  have h (o i : Bool) := Briar.result s hθ hσ
    (Tansy.regular hd s.move hu s.step s.smooth 8 z.w o i)
    (soft_screen s.move hu s.step s.smooth 8 𝑩 𝑼 o i)
    (smooth hZ s.move hu s.step s.smooth o 8) (sq_nonneg _) zero_le_one (hs o i) (hn o i) hr hw h₂
  exact ⟨regular_four (fun o i => (h o i).1),regular_four (fun o i => (h o i).2)⟩

end Tansy
end Moat
