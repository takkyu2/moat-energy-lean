module

public import Moat.PatchRead

/-! # The packet source versus the middle kernel at dilute density
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Patchwork
open Moat.Chords Moat.Shear Moat.Fringe
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}
open Moat.Ascent
variable {x z a b ε β δ : ℝ} {m n j : ℕ}
open Moat.Spectral Moat.Dual Moat.Localized Moat.Mirror
variable {N : ℕ} {ψ : Wave (Site L)} {H K ω ρ : ℝ}
    {Z I : Type} [Fintype Z] [Nonempty Z] [Fintype I]
    {T : Site L → Bool × I × J → Op Z (Site L)}
    {X Y P Q : ℝ} {u : Bool → I → Site L → ℝ} {w : Bool → J → Site L → ℝ}

theorem near
    (s : Zone x z) (hC : 0 < C) (hA : 0 ≤ A) (hH : 0 < H) (hK : 1 ≤ K)
    (hω : 1 < ω) (hε : 0 < ε) (hε' : ε ≤ 1) (hβ : β ≤ 1)
    (ha : 0 < a) (hab : a ≤ b)
    (h₁ : 4 ≤ a*z) (h₂ : b < z) (h₃ : 1+C ≤ a*z)
    (h₄ : b*x^2*z^2 ≤ 1/100) (h₅ : Ascent.inner x z ≤ 1/20)
    (h₆ : 8*Ascent.inner x z ≤ β) (h₇ : 30/ε/b ≤ z) (h₈ : 21 ≤ z)
    (ha' : √H*(1+C)*(2*farCost α B*(a/b)) ≤ t/2)
    (hc : √H*(1+C)*(20*total α B K*(1+(1+C)/b)+2*edgeCost α A) ≤ t/2*z)
    (hl : 1 ≤ x^3/z * L) (hψ : State .hard N ψ)
    (hn : (N:ℝ) ≤ C*x^4*volume L) (hk : kinetic ψ ≤ C*x^10/z^2 * volume L)
    (hi : ∀ y i, idle ω (T y i)) (hT : ∀ y v, ∑ i, ‖T y i v‖^2 ≤ H/(x^2*z^2)*‖v‖^2)
    (hu : ∀ o, Packet (b*x^2*z^2) r X P B (u o)) (hw : ∀ o, Packet (b*x^2*z^2) r Y Q B (w o))
    (he : Ends α η A u w) (hr : b*x^2*z^2 ≤ r) (hr' : r ≤ K^2*(b*x^2*z^2)) :
    let m := middle (L:=L) x z ε β
    let W := lift α (slope (b*x^2*z^2) X Y) (couple u w)
    |score ω (b*x^2*z^2) T (couple u w) ψ -
      Orbit.test ω (Trio.smooth (Belt.patch L a x z) W) T (rank m m) ψ| ≤ t*x^4*volume L := by
  have hx := s.pos
  have hz := s.zpos
  have hb := ha.trans_le hab
  have hab' : a*x^2*z^2 ≤ b*x^2*z^2 := by gcongr
  obtain ⟨j,hj,h,hh,hh',hh₁,hj'⟩ := width_choice s ha hab h₁ h₄
  have hh₀ := lt_of_lt_of_le (by positivity : 0 < x^3/z) hh
  have hea : (1+C)*x^2 ≤ a*x^2*z^2 := by
    have he' := h₃.trans (le_mul_of_one_le_right (by positivity) s.one)
    linarith only [mul_le_mul_of_nonneg_right he' (sq_nonneg x)]
  have hL := hl.trans (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _))
  have hd := Shear.inner_pos s
  obtain ⟨hn₀,hn₁,hk₁⟩ := resources s hC hh hn hk
  have hG : 0 < H/(x^2*z^2) := by positivity
  have hm := Fringe.free hω hG hi hT
  have ht : 3 ≤ b*z := by linarith only [h₁,mul_le_mul_of_nonneg_right hab hz.le]
  have ht' := replace hu hw he hK hr hr' h₄ hm (by positivity) hn₀ hh₀ hL
    hψ hA hj' hh₁ hab' hea (cover s ht)
    (c:=middle x z ε β) (fun k => (cut_bounds hε hd h₅ (Belt.count ε z) β k).1)
    (core s hε hε' h₅ h₆ (thin s h₂)) (fill s hε hε' hβ hb h₅ h₆ h₇ h₈)
  have hB := (hu false).nonneg
  have hg := gain_pos α
  have hf := budget_pos α hB
  exact (rescale hG ht').trans
    (paid s hb ha (by positivity) (total_pos α hB hK) (by unfold farCost; positivity)
      (by unfold edgeCost; positivity) hH.le hj hh' hn₁ hk₁ ha' hc)

end Patchwork
end Moat
