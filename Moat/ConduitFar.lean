module

public import Moat.ConduitPrice

/-! # The actual multiplier on the remote arcs with a modulated auxiliary return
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

open Moat.Axial

theorem far (I : Type) [Fintype I] [Nonempty I]
    {ρ τ a h : ℝ} (hα : 0 < α) (hα' : α ≤ 1) (hc : 1 < c)
    (hC : 2 ≤ C) (hC₁ : (1+ε)*π ≤ C) (hC₂ : c/(2*π*α) ≤ C)
    (hC₃ : Tariff.checkBound α ≤ C) (hC₄ : Tariff.price ε ε ≤ C^2)
    (hC₅ : α⁻¹ ≤ C) (hh : 0 < h) (hC₆ : h^2 ≤ C)
    (hR : R₁ ≤ R₂) (hd : 0 < d) (hdr : d ≤ R₁)
    (he : 0 < ε) (he' : ε ≤ 1) (hβ : 0 < β) (hβ' : β ≤ 1)
    (hr : 1 < r) (ht : 0 < t) (ha : 0 < a) (hsmall : (4*r*Tariff.price ε ε+1)*h*a ≤ t)
    (hB : 1 ≤ B₀) (hΛ : B₀ ≤ Λ) (hs : Cutback.price C (1+C) frameBudget R₁ R₂ Λ B₀ ≤ t)
    (htune : Tariff.Tune α B₀ ε δ ρ τ) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ z : ℝ in atTop, ∀ x, Zone x z → ∀ (L : ℕ) [NeZero L],
      1 ≤ x^3/z * L → Atlas.step L ≤ η * Ascent.inner x z →
      let w := Ascent.width x z
      let e := d*x^2*z^2
      w ≤ τ → Atlas.step L ≤ w → 4*Atlas.step L ≤ ρ*w →
      B₀*w < Ascent.inner x z → B₀*w ≤ β → Λ*w ≤ e/4 →
      ∀ {N : ℕ} {ψ : Wave (Site L)}, State .hard N ψ → (N:ℝ) ≤ 2*x^4*volume L →
      kinetic ψ ≤ h^2*(x^10/z^2)*volume L →
      ∀ {Y Z Z₀ : Finset (Site L)} {χ : Site L → ℝ} {R s D v θ : ℝ},
      Pane.Frame (e/16) Y → Pane.Frame v Z → Plateau.Window s R ε Z₀ → (∀ k, gap k 0 ≤ 2*D → χ k = 1) →
      6*(R+16*s)+28*v ≤ D → 2*(R+16*s) ≤ ε*α →
      e ≤ v → 14*v ≤ R₁*x^2*z^2 → 2*(R+16*s) ≤ R₂*x^2*z^2 →
      e ≤ θ → e ≤ s → e ≤ α → 2*θ ≤ α/4 → 2*θ ≤ min η (1/2)/2 →
      ∀ (i j l : I) (u : ℝ) (M M' : Site L → Bool × Label L → Op I (Site L)),
      let σ := Plateau.gate Z₀ (Aperture.disk L R) (Aperture.disk L (R+16*s))
      let f := EdgeMask.arcPart L α B₀ w
      let F := Tariff.high α B₀ w (Aperture.disk L R) (Aperture.disk L (R+16*s))
        (Ray.offset L δ x z) f
      let T := Beacon.mainTest r i Z θ u M
      let U := errorTest r i j Z θ u (Λ*w) χ M M'
      let V := M+modulate χ center M'
      (∀ o y, idle r (T o y)) → (∀ o y v, ‖T o y v‖ ≤ 1*‖v‖) →
      (∀ y, Ray.aligned (fun o => T o y (record I r ψ))) →
      (∀ o y, idle r (U o y)) → (∀ o y v, ‖U o y v‖ ≤ a*‖v‖) →
      (∀ y k, idle r (V y k)) → (∀ y k, Relay.restricted (Ascent.inner x z) r (V y k)) →
      (∀ y v, ∑ k, ‖V y k v‖^2 ≤ C/x^4*‖v‖^2) →
      (∀ y v, ∑ k, ‖Relay.privateList r l (byAxis (Label L) F) V y k v‖^2 ≤ C/(x^2*z^2)*‖v‖^2) →
      w*(max (|Sill.target σ r f (T+U) ψ|-4*t*x^4*volume L) 0)^2 ≤
        (rate r ε c (1+ε) (Tariff.price ε ε)*(Ray.quota r T ψ+x^4*Relay.energy r V ψ) +
          2*t*volume L)*Truncated.band (β^2) ψ := by
  have hb := Tariff.price_pos he he.le
  have hα₀ := zero_lt_one.trans_le hB
  have hδ := htune.2.2.2.2.2.2.2.1.1
  have hC' : 0 < C := by linarith
  obtain ⟨η,hη,h₁⟩ := joint I hα hc (le_add_of_nonneg_right he.le)
    hC hC₁ hC₂ budget_pos.le hR hd hdr he he' hβ hβ' hr ht hδ hb.le hC₄ hB hΛ hs
  refine ⟨η,hη,?_⟩
  filter_upwards [h₁,Ray.eventually_small Bool (4000000*a) C δ (pow_pos ha 2)]
    with z h₂ h₃ x p L inst hL hS
  intro w e hw hl hm hi hb' hΛ' N ψ hψ hn hk Y Z Z₀ χ R s D v θ hy hz hZ hW hD
    hR' hev hv hR₂ het hes hea ht' ht₀ i j l u M M' σ f F T U V hT hT' hT₀ hU hU' hV hV' hV₁ hV₂
  have hpos : 0 < e := by linarith only [hy.1]
  have hw₀ : 0 < w := p.width_pos
  have hδ₀ := (Tariff.configured hα hα₀ htune hw₀ hw hl hm).2.2.2.1
  have hf := EdgeMask.supported L hα B₀ w
  obtain ⟨hQ,hQ',hF,hF',hF₁⟩ :=
    Tariff.budget hα hα' hα₀ he he.le htune hw₀ hw hl hm hZ hR' hf hi
  have hQ₁ (o : Bool) (k : Site L) : |Tariff.low α B₀ w o k| ≤ C/w :=
    (hQ o k).trans (div_le_div_of_nonneg_right hC₅ hw₀.le)
  have hF₂ (o : Bool) (k : Site L) : ∑ j, (F o j k)^2 ≤ C/2 :=
    (hF₁ o k).trans (by gcongr)
  have hends := Axial.ends hz hy hZ hα he.le hR' (hpos.trans_le het) ht' ht₀
    (by linarith only [het,ht₀,hpos]) (min_le_right ..)
  have hgrid := fun o => budget (Axial.grid hz hy het hev hv o)
    (le_max_left _ (Sill.envelope EdgeMask.expense))
  have hbeam := fun o => budget (EdgeMask.beam_packet hy hZ hα hα' hea hes hR₂ o)
    (le_max_right Axial.price _)
  have hvol := volume_pos L
  have hk' : kinetic ψ ≤ C*x^10/z^2*volume L := by
    rw [←mul_div_assoc] at hk
    exact hk.trans (by gcongr)
  have h₄ := h₂ x p L hL hS (V:=V) (F:=F) l hψ hn hk' hF hF' hF₂ hV hV' hV₁ hV₂
    hgrid hbeam hends (Axial.inside hy _ _) (EdgeMask.beam_inside hy _ _ _)
    σ (Tariff.low α B₀ w) f (fun k => Tariff.band k*f k) T (Sieve.gate hZ) hQ₁ hQ' hf.1
    (EdgeMask.radial_bound hα hi hb' L) hT hT' hT₀
  have h₅ := near_field p hr (Sieve.gate hZ) hU hU' hδ hδ₀ hC' hC₄ hb.le ha hh
    hQ₁ hQ' hf.1 hψ hn hk (h₃ x p) hsmall
  have h₆ := identity hr hα hy hΛ' ((mul_le_mul_of_nonneg_right hΛ hw₀.le).trans hΛ')
    hz hW hZ hD i j θ u (Ray.offset L δ x z) M M' ψ
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _)
    (combine h₆ h₅) 2) hw₀.le) h₄

end Conduit
end Moat
