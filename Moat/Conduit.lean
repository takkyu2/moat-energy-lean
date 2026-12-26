module

public import Moat.BeaconRoute

/-! # The high test after a second record and a local momentum filter
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Conduit
open Moat.Chords Moat.Patchwork
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}
open Moat.Receiver Moat.Ascent Moat.Mirror Moat.Cloud Moat.Spectral
variable {α c b ε β δ R₁ R₂ D Λ B₀ : ℝ}

open Moat.Cutback

theorem move_total {a b g t x y : ℝ}
    (h : |a-b| ≤ t*x^4*y) (h' : |2*a+g| ≤ t*x^4*y) :
    |2*b+g| ≤ 3*t*x^4*y := by
  rw [abs_le] at *
  constructor <;> linarith only [h,h']

theorem trim
    (I : Type) [Fintype I] [Nonempty I] (hα : 0 < α) (hc : 1 < c) (hA : 1 ≤ A)
    (hC : 2 ≤ C) (hC₁ : A*π ≤ C) (hC₂ : c/(2*π*α) ≤ C)
    (hD : 0 ≤ D) (hR : R₁ ≤ R₂) (hd : 0 < d) (hdr : d ≤ R₁)
    (he : 0 < ε) (he' : ε ≤ 1) (hβ : 0 < β) (hβ' : β ≤ 1)
    (hr : 1 < r) (ht : 0 < t)
    (hB : 1 ≤ B₀) (hΛ : B₀ ≤ Λ) (hs : price C (1+C) D R₁ R₂ Λ B₀ ≤ t) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ z : ℝ in atTop, ∀ x, Zone x z → ∀ (L : ℕ) [NeZero L],
      1 ≤ x^3/z * L → Atlas.step L ≤ η * Ascent.inner x z →
      ∀ {K H : Type} [Fintype K] [Fintype H]
      (j : I) {N : ℕ} {ψ : Wave (Site L)} {F : Bool → H → Site L → ℝ}
      {V : Site L → Bool × K → Op I (Site L)}
      {u : Bool → K → Site L → ℝ} {w : Bool → H → Site L → ℝ}
      {X P Y Q : ℝ},
      State .hard N ψ → (N:ℝ) ≤ 2*x^4*volume L → kinetic ψ ≤ C*x^10/z^2*volume L →
      (∀ v, Receiver.inside (Ascent.inner x z) (F v)) →
      (∀ v, ∑ j, area (F v j) ≤ b*Ascent.width x z*volume L) →
      (∀ v q, ∑ j, F v j q ^ 2 ≤ C/2) →
      (∀ y k, idle r (V y k)) → (∀ y k, Relay.restricted (Ascent.inner x z) r (V y k)) →
      (∀ y v, ∑ k, ‖V y k v‖^2 ≤ C/x^4*‖v‖^2) →
      (∀ y v, ∑ k, ‖Relay.privateList r j (byAxis K F) V y k v‖^2 ≤ C/(x^2*z^2)*‖v‖^2) →
      (∀ v, Packet (d*x^2*z^2) (R₁*x^2*z^2) X P D (u v)) → (∀ v, Packet (d*x^2*z^2) (R₂*x^2*z^2) Y Q D (w v)) →
      Ends α (min η (1/2)) A u w →
      (∀ v, Receiver.inside (d*x^2*z^2) (u v)) → (∀ v, Receiver.inside (d*x^2*z^2) (w v)) →
      let S := 2*Receiver.line r F V (restrict (Λ*Ascent.width x z) u)
        (restrict (B₀*Ascent.width x z) w) ψ
      let cost := Receiver.rate r ε c A b*(x^4*Relay.energy r V ψ) + t*volume L
      ∃ G : ℝ, |S + G| ≤ 3*t*x^4*volume L ∧
        Ascent.width x z*G^2 ≤ cost*Belt.load (Belt.count ε z) ε (Ascent.inner x z) β ψ := by
  have hC₀ : 0 < C := by linarith only [hC]
  have hA₀ := zero_le_one.trans hA
  let R := 1+R₂/d
  have h₀ := hd.trans_le hdr
  have h₂ := h₀.trans_le hR
  have hR' : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  have hb' : R₂ ≤ R^2*d := by
    apply (div_le_iff₀ hd).mp
    exact (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)).trans
      (le_self_pow₀ hR' (by decide))
  obtain ⟨ρ,a,hρ,ha,_,hp₀⟩ := Patchwork.uniform hC₀ hA₀ hD hC₀ hR' ht hr
    hα he he' hβ hβ' hd
  obtain ⟨η,hη,hh₀⟩ := Belt.uniform hα hc hA₀ hC₀ hC₁ hC₂ he he' hρ hr ha ht
  refine ⟨η,hη,?_⟩
  filter_upwards [hp₀,hh₀,eventually_price (a:=d) hη,eventually_price (a:=Λ) hd,
    eventually_price (a:=d) (by norm_num : 0 < (1:ℝ)/100)]
    with z h₁ hv h₃ h₆ h₇ x sx L inst hL hS
  intro K H _ _ j N ψ F V u w X P Y Q hψ hn hk hq hF hQ hV hV' hV₁ hT₀ hu hw hends hu' hw'
  have hz := sx.zpos
  have hx := sx.pos
  have hn' : (N:ℝ) ≤ C*x^4*volume L := hn.trans (by have := volume_pos L; gcongr)
  have h₅ : d*x^2*z^2 ≤ 1/100 := by
    rw [mul_assoc]
    exact sx.gain₂ hd.le h₇ (by decide : 2 < 100)
  have hm : R₂*x^2*z^2 ≤ R^2*(d*x^2*z^2) := by
    linarith only [mul_le_mul_of_nonneg_right hb' (show 0 ≤ x^2*z^2 by positivity)]
  have hu₁ := fun v => wider (hu v) (show R₁*x^2*z^2 ≤ R₂*x^2*z^2 by gcongr)
  let T := Relay.privateList r j (byAxis K F) V
  let W := Patchwork.lift α (Patchwork.slope (d*x^2*z^2) X Y) (couple u w)
  have h₄ : d*x^2*z^2 ≤ η * Ascent.inner x z := by
    have h := h₃.trans (mul_le_mul_of_nonneg_left
      (le_self_pow₀ sx.one (by decide : 20 ≠ 0)) hη.le)
    rw [Ascent.inner]
    linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ x^2*z^2 by positivity)]
  have hW : Shear.Located α η (Ascent.inner x z) A (fold W) :=
    fold_located (by
      intro v hv'
      obtain ⟨o,i,j,hi,hj,hg,ha',hc',hb₁,hs'⟩ := ((paired hu₁ hw hends).position hv').2
      exact ⟨o,i,j,⟨hi.trans h₄,hj.trans h₄,hg.trans h₄,ha'.trans (min_le_left ..),
        hc'.trans (min_le_left ..),hb₁⟩,hs'⟩)
  have hT : ∀ y k, idle r (flat T y k) := fun y _ => idle_list hV j (byAxis K F) y _
  have hT₁ : ∀ y v, ∑ k, ‖flat T y k v‖^2 ≤ C/(x^2*z^2)*‖v‖^2 := by
    intro y v
    rw [flat_sum]
    exact hT₀ _ _
  have hT₂ : ∀ y v, ∑ k, ‖T y k v‖^2 ≤ C*z^10/x^2*‖v‖^2 := by
    intro y v
    refine (hT₀ y v).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=12) sx.one)
      (show 0 ≤ C*x^2 by positivity)]
  have hq' (v : Site L) : ∑ j, bothAxes F j v ^ 2 ≤ C :=
    (both_sum hQ v).trans_eq (by ring)
  have hh := hv x sx L hS (β:=β) (b:=b) (B:=byAxis K F) (V:=V) j rfl hW
    (by_common K F) hV (fun k => hF k.1) hV₁ hq' hψ hn' hk
    (fun k => hq k.1) hV' hT₂
  have hcomp := h₁ x sx L hL (T:=flat T) hψ hn' hk hT hT₁ hu₁ hw hends
    (by have := hdr.trans hR; gcongr) hm
  dsimp only at hcomp
  rw [fold_test,physical hr j V F hu' hw'] at hcomp
  have hv₀ := reduce sx hr hC₀ j hT hT₁ hψ hC₀ hn' hk hu hw hu' hw' hB hΛ h₆ h₅ hL hd hdr hR
  have hl := hv₀.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hs (pow_pos hx 4).le) (volume_pos L).le)
  exact ⟨_,move_total hl hcomp,hh⟩

end Conduit
end Moat
