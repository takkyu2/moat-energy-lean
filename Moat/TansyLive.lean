module

public import Moat.TansyBound

/-! # Support of the uncontracted and contracted terminal signal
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


theorem span (s : Mesh L z) (hd : Offset.Tame C φ) (hw : 𝒲 ≤ 1/2)
    (hv : displacement 𝒳 8 z.w φ o i P ≠ 0) : gap P 0 ≤ 𝒲 := by
  have h₁ : z.w ≤ C*z.w := le_mul_of_one_le_left s.width.le hd.one
  have hr := support s.width hd (by linarith only [hw]) s.ready s.small hv
  linarith only [hr,s.shift,h₁,s.inner,s.narrow]

theorem live (s : Mesh L z) (hd : Offset.Tame C φ) (hb : 𝜎 < 𝑩) (hw : 𝒲 ≤ 1/2)
    (hv : 𝔇 P q ≠ 0) :
    gap P 0 ≤ 𝒲 ∧ 𝑩 ≤ height q ∧ ∃ o, jac o q ≤ 𝑼 := by
  by_contra hn
  apply hv
  unfold added
  have he (o i : Bool) :
      displacement 𝒳 8 z.w φ o i P * screen 𝒳 8 𝑩 𝑼 o i q = 0 := by
    by_contra h₀
    have ht := screen_live s.small (s.shift.trans hb.le) (inside s) (right_ne_zero_of_mul h₀)
    exact hn ⟨span s hd hw (left_ne_zero_of_mul h₀),ht.1,o,ht.2⟩
  simp only [he,Complex.ofReal_zero,zero_smul,sum_const_zero,smul_zero]

theorem off (s : Mesh L z) (hd : Offset.Tame C φ) (hb : 𝜎 < 𝑩) (hw : 𝒲 ≤ 1/2)
    (hv : -𝔇 P q ≠ 0) : q ∉ 𝕊 ∧ 𝜎^2 ≤ height q^2 := by
  have he := hb.trans_le (live s hd hb hw (neg_ne_zero.mp hv)).2.1
  exact ⟨fun h => he.not_ge ((mem_shell.mp (edges_subset _ _ _ h)).trans s.core),
    pow_le_pow_left₀ s.narrow.le he.le _⟩

end Tansy
end Moat
