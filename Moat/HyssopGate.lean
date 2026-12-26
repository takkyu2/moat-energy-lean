module

public import Moat.HyssopModel

/-! # Support and both signed weights on the active wave packets
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Hyssop
open Moat.Chords Moat.Shear Moat.Tray Moat.Pane Moat.Axial
open Contour LZ Tiles Moat.Balsa Moat.Tansy Moat.Quill Moat.Flax
variable {L : ℕ} [NeZero L] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {Z : Finset (Site L)} {n ε x C w α B θ a e b H r : ℝ}
    {k l v P q ζ : Site L} {o i : Bool} {z : Size}
    {Y : Bool → Site L → E} {φ : Momentum → ℝ}
    {T : Skein.Input L (Bool × Axial.Label L) E}
local notation "𝑉" => volume L
local notation "𝜎" => z.σ
local notation "𝜃" => z.θ
local notation "𝒳" => (Cloud.part L z.u)
local notation "𝑩" => z.w/(32*C)
local notation "𝑼" => z.α
local notation "𝒲" => (8*(C*z.w))
local notation "𝔇" => (Tansy.added 𝒳 Z 8 z.w 𝑩 𝑼 φ T)
local notation "𝜹" => (2*((8:ℕ):ℝ)*z.u)
local notation "𝜂" => (C*(z.w⁻¹*(12*(2*𝜹))))
local notation "𝑯" => (z.w/n*𝑉)
set_option exponentiation.threshold 5000

local notation "𝑰" => (ideal z.w n φ Y)
local notation "𝒇" => (displacement 𝒳 8 z.w φ)
local notation "𝒔" => (screen 𝒳 8 𝑩 𝑼)
local notation "𝒅" => (Hyssop.weight z.w φ)

def gate (z : Size) (C : ℝ) (φ : Momentum → ℝ) (P q : Site L) (o : Bool) :=
  ∑ i, displacement (Cloud.part L z.u) 8 z.w φ o i P *
    screen (Cloud.part L z.u) 8 (z.w/(32*C)) z.α o i q

theorem bound (s : Mesh L z) (hd : Offset.Tame C φ) (P q : Site L) (o : Bool) :
    |gate z C φ P q o| ≤ 2*C := by
  have hh (i : Bool) : |𝒇 o i P| ≤ C := by
    rw [Tansy.displacement,Tray.integrate,←sub_zero (∑ a : Site L, _)]
    exact Wren.mean (Tray.nonnegative _ _) (Tray.probability s.ready 8) fun a _ => by
      rw [sub_zero]; exact Tansy.bounded hd ..
  have hb (i : Bool) : |𝒇 o i P * 𝒔 o i q| ≤ C := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Tansy.screen_unit ..)).trans (hh i)
  rw [gate,Fintype.sum_bool,two_mul]
  exact (abs_add_le ..).trans (add_le_add (hb true) (hb false))

theorem localize (s : Mesh L z) (hd : Offset.Tame C φ) (hL : 4 ∣ L)
    (h : Ribbon.Scale x L α B z.w) (hc : C ≤ 1/x) (he : ε ≤ 1)
    (ht : θ ≤ x^360) (hs : Active θ (ε*z.w) Y)
    (hb : 3*𝜎 < 𝑩) (hw : 𝒲 ≤ 𝑼/4)
    (hx : 4*x^350 ≤ 1/8) (hu : 𝒲+𝜹 ≤ 1/4)
    (hr : 2*C*(2*𝑩+𝜹+ε*z.w+4*x^350*(4*(C*z.w))) ≤ z.w)
    (ha : θ+𝒲+𝜹 ≤ 𝑼/2) :
    Mint.Near 𝒲 𝑩 𝔇 ∧ Mint.Near 𝒲 𝑩 𝑰 ∧
    ∀ P q o, fourier (Y o) (P+q) ≠ 0 → |gate z C φ P q o - 𝒅 P (P+q) o| ≤ 2*𝜂 := by
  have hw' : C*z.w ≤ 1 := by linarith only [hw,s.angle]
  have hw₁ := mul_le_of_le_one_left s.width.le he
  have hp : 0 < C := zero_lt_one.trans_le hd.one
  have hh (o : Bool) (ζ : Site L) (hζ : fourier (Y o) ζ ≠ 0) :
      ‖land (spin L o (sign o ζ) ζ)-LZ.Q‖ ≤ x^350 ∧
      2*C*(2*𝑩+𝜹+height ζ+4*x^350*(4*(C*z.w))) ≤ z.w ∧
      jac o ζ+𝒲+𝜹 ≤ 𝑼/2 := by
    obtain ⟨h₁,h₂⟩ := hs _ _ hζ
    exact ⟨Hyssop.close h (h₁.trans hw₁) (h₂.trans ht),le_trans (by gcongr) hr,by
      linarith only [ha,h₂]⟩
  refine ⟨?_,?_,?_⟩
  · intro P q hq
    have hf := Tansy.live s hd (by linarith only [hb,s.narrow]) (by linarith only [hw,s.angle]) hq
    exact ⟨hf.1,hf.2.1⟩
  · intro P q hq
    obtain ⟨o,ho,hζ⟩ := Hyssop.live hq
    obtain ⟨hz,hd',-⟩ := hh o _ hζ
    have hz' : 0 ≤ C*z.w := mul_nonneg hp.le s.width.le
    refine ⟨by linarith only [Tansy.small s.width hd hw' ho,hz'],?_⟩
    refine Tansy.lifted hL h hd hc hw' hz (le_trans ?_ hd') rfl ho
    have h₀ := s.move
    have h₁ := s.width
    gcongr
    have h₃ : 0 ≤ 𝜹 := by positivity
    have h₄ : 0 < 𝑩 := by positivity
    exact le_add_of_le_of_nonneg (le_mul_of_one_le_left h₄.le (by norm_num)) h₃
  intro P q o hζ
  obtain ⟨hz,hd',ha'⟩ := hh o _ hζ
  have h₁ (i : Bool) := Tansy.approx (P:=P) (q:=q) (σ:=𝑩) hL h hd hc hw' hz hx hu hd'
    s.ready s.small rfl ha' i
  have heq : 𝒅 P (P+q) o = ∑ i : Bool, if i=sign o (P+q) then
      Tansy.raw z.w φ o (sign o (P+q)) P else 0 := by simp [Hyssop.weight]
  rw [gate,heq,←sum_sub_distrib]
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i _ => h₁ i).trans_eq (by simp))

end Hyssop
end Moat
