module

public import Moat.PatchMiddle

/-! # Passing directly from the two-leg packet test to the comparable high pairs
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

theorem choose_width (hb : 0 < b) (ht : 0 < t) (hC : 0 < C) (hB : 0 ≤ B)
    (α H : ℝ) :
    ∃ a, 0 < a ∧ a ≤ b ∧ √H*(1+C)*(2*farCost α B*(a/b)) ≤ t/2/2 := by
  let S := √H*(1+C)*(2*farCost α B)
  have hv := budget_pos α hB
  have hg := gain_pos α
  have hs : 0 ≤ S := by unfold S farCost; positivity
  have hp : 0 < S+t/2/2 := by positivity
  refine ⟨b*(t/2/2)/(S+t/2/2),by positivity,(div_le_iff₀ hp).mpr ?_,?_⟩
  · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hs) hb.le
  rw [←mul_assoc,show b*(t/2/2)/(S+t/2/2)/b = (t/2/2)/(S+t/2/2) by field_simp]
  change S*((t/2/2)/(S+t/2/2)) ≤ t/2/2
  rw [←mul_div_assoc,div_le_iff₀ hp,mul_comm S]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem uniform
    (hC : 0 < C) (hA : 0 ≤ A) (hB : 0 ≤ B) (hH : 0 < H) (hK : 1 ≤ K) (ht : 0 < t)
    (hω : 1 < ω) (hα : 0 < α) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hβ : 0 < β) (hβ' : β ≤ 1) (hb : 0 < b) :
    ∃ ρ a, 1 ≤ ρ ∧ 0 < a ∧ a ≤ b ∧ ∀ᶠ z : ℝ in atTop, ∀ x, Zone x z →
      ∀ (L : ℕ) [NeZero L], 1 ≤ x^3/z * L →
      ∀ {Z I J : Type} [Fintype Z] [Nonempty Z] [Fintype I] [Fintype J]
      {N : ℕ} {ψ : Wave (Site L)} {T : Site L → Bool × I × J → Op Z (Site L)}
      {u : Bool → I → Site L → ℝ} {w : Bool → J → Site L → ℝ} {r X P Y Q η : ℝ},
      State .hard N ψ → (N:ℝ) ≤ C*x^4*volume L → kinetic ψ ≤ C*x^10/z^2 * volume L →
      (∀ y i, idle ω (T y i)) → (∀ y v, ∑ i, ‖T y i v‖^2 ≤ H/(x^2*z^2)*‖v‖^2) →
      (∀ o, Packet (b*x^2*z^2) r X P B (u o)) → (∀ o, Packet (b*x^2*z^2) r Y Q B (w o)) →
      Ends α η A u w → b*x^2*z^2 ≤ r → r ≤ K^2*(b*x^2*z^2) →
      let W := lift α (slope (b*x^2*z^2) X Y) (couple u w)
      |score ω (b*x^2*z^2) T (couple u w) ψ +
        Orbit.test ω (Trio.smooth (Belt.patch L a x z) W) T
          (Belt.mask (Belt.count ε z) ε (Ascent.inner x z) β ρ) ψ| ≤ t*x^4*volume L := by
  obtain ⟨ρ,hρ,hf⟩ := Fringe.uniform hC (mul_nonneg hA pi_pos.le) hH (half_pos ht)
    hω hα hε hε' hβ hβ'
  obtain ⟨a,ha,hab,ha'⟩ := choose_width hb ht hC hB α H
  refine ⟨ρ,a,hρ,ha,hab,?_⟩
  filter_upwards [hf a b ha hab,eventually_price (a:=4) ha,eventually_gt_atTop b,
    eventually_price (a:=1+C) ha,eventually_price (a:=b) (by norm_num : 0 < (1:ℝ)/100),
    eventually_price (a:=1) (by norm_num : 0 < (1:ℝ)/20),eventually_price (a:=8) hβ,
    eventually_ge_atTop (30/ε/b),eventually_ge_atTop 21,
    eventually_price (a:=√H*(1+C)*(20*total α B K*(1+(1+C)/b)+2*edgeCost α A))
      (half_pos (half_pos ht))] with z hf' h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ hc x s L inst hl
  intro Z I J _ _ _ _ N ψ T u w r X P Y Q η hψ hn hk hi hT hu hw he hr hr'
  have hd : b*x^2*z^2 ≤ 1/100 := by
    rw [mul_assoc]
    exact s.gain₂ hb.le h₄ (by decide : 2 < 100)
  have hd' : Ascent.inner x z ≤ 1/20 := by
    simpa only [one_mul,Ascent.inner] using s.gain₂ zero_le_one h₅ (by decide : 22 < 100)
  have ha₀ := near s hC hA hH hK hω hε hε' hβ' ha hab h₁ h₂ h₃ hd hd'
    (s.gain₂ (by norm_num) h₆ (by decide : 22 < 100)) h₇ h₈ ha' hc hl
    hψ hn hk hi hT hu hw he hr hr'
  obtain ⟨_,_,_,hh,_,hh',_⟩ := width_choice s ha hab h₁ hd
  have hL := hl.trans (mul_le_mul_of_nonneg_right (hh.trans hh') (Nat.cast_nonneg _))
  have hw' := paired hu hw he
  have hq := hf' x s L hL hψ hn hk hi hT (hw'.bound hA)
    (fun _ hh => (hw'.position hh).1)
  dsimp only at ha₀ hq ⊢
  have tri (f g h : ℝ) : |f+h| ≤ |f-g| + |g+h| := by
    convert abs_add_le (f-g) (g+h) using 2; ring
  exact (tri _ _ _).trans ((add_le_add ha₀ hq).trans_eq (by ring))

end Patchwork
end Moat
