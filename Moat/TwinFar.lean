module

public import Moat.TwinProvision

/-! # Sharp remote estimate with explicit tests and an arbitrary local list
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Twin
open Moat.Chords Moat.Shear Moat.Spectral Moat.Ascent Moat.Pane
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}

open Moat.Escort Moat.Axial Moat.Mirror Moat.Receiver Moat.Cloud Moat.Aperture
variable {x z H δ w m β u c b θ a s τ ε D R β₀ Λ ρ : ℝ}
    {N : ℕ} {ψ : Wave (Site L)} {Z W Y Z₀ : Finset (Site L)}
    {I : Type} [Fintype I] [Nonempty I] {i₀ i₁ i₂ i₃ i j l : I}
    {J₀ : Type} [Fintype J₀] {U : J → Site L → ℝ} {Q₀ : Bool → J₀ → Site L → ℝ}
    {f g : Site L → ℝ}
local notation "𝒵" => pieces L r
local notation "𝑌" => pieces L s
local notation "𝑉" => volume L
local notation "𝒇" => Axial.core (L:=L) θ τ
local notation "𝒈" => outer (L:=L) θ τ t
local notation "𝑭" => clip 𝑌 θ τ
local notation "𝑬" => parts 𝑌 (scarf θ τ u β₀)
local notation "𝑸" => Roving.grid 𝒵 Q₀

variable {R₁ R₂ B₀ γ C₀ ξ κ ρ₀ τ₀ : ℝ}
set_option maxHeartbeats 1200000 in
theorem far (hp : Scheme i₀ i₁ i₂ i₃ i j l)
    (hα : 0 < α) (hα' : α ≤ 1) (hc : 1 < c) (hd : 1 < d) (hd' : d ≤ 2)
    (hC : 4 ≤ C) (hC₁ : (1+ξ)*π ≤ C) (hC₂ : c/(2*π*α) ≤ C)
    (hC₃ : Tariff.checkBound α ≤ C) (hC₄ : Tariff.price ξ ξ ≤ C^2)
    (hC₅ : α⁻¹ ≤ C) (hh : 0 < C₀) (hC₆ : C₀^2 ≤ C)
    (hC₇ : 4*Roving.cost I d (Tariff.price ξ ξ) ≤ C)
    (hR₁ : R₁ ≤ R₂) (hκ : 0 < κ) (hκ' : κ ≤ R₁)
    (hξ : 0 < ξ) (hξ' : ξ ≤ 1) (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (ha : 0 < a) (hsmall : (4*d*Tariff.price ξ ξ+1)*C₀*(3*ε) ≤ a)
    (hB : 1 ≤ B₀) (hΛ : B₀ ≤ Λ)
    (hcut : Cutback.price C (1+C) Conduit.frameBudget R₁ R₂ Λ B₀ ≤ a)
    (htune : Tariff.Tune α B₀ ξ δ ρ₀ τ₀)
    (hβ : 0 < β) (hm : 0 < m) (hm' : m ≤ ε) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hβ₀ : 0 < β₀) (hR : Beacon.fee I d * (R*Λ) + 1/β₀^2 ≤ ε^2)
    (hD : 0 ≤ D) (hsm : 4*(m+β^2*m+b^2*(2*D)) ≤ ε^2)
    (hH : 1 ≤ H) (h₁ : Beacon.startCost*(2*β₀^2)*(C₀^2/H^2) ≤ m) (hρ : 0 ≤ ρ) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ z : ℝ in atTop, ∀ x, (p : Zone x z) → ∀ (L : ℕ) [NeZero L],
      1 ≤ x^3/z * L → Atlas.step L ≤ η * Ascent.inner x z →
      let w := Ascent.width x z
      let e := κ*x^2*z^2
      let u := Λ*w
      let τ := Crest.depth H x z
      w ≤ τ₀ → Atlas.step L ≤ w → 4*Atlas.step L ≤ ρ₀*w →
      B₀*w < Ascent.inner x z → B₀*w ≤ γ → u ≤ e/4 →
      ∀ {N : ℕ} {ψ : Wave (Site L)}, State .hard N ψ → (N:ℝ) ≤ 2*x^4*volume L →
      kinetic ψ ≤ C₀^2*(x^10/z^2)*volume L →
      ∀ {Y Z₀ W : Finset (Site L)} {R₀ v r s θ t : ℝ},
      Pane.Frame (e/16) Y → Pane.Frame s (pieces L s) → Plateau.Window v R₀ ξ Z₀ →
      6*(R₀+16*v)+28*s ≤ 3*r → 2*(R₀+16*v) ≤ ξ*α →
      e ≤ s → 14*s ≤ R₁*x^2*z^2 → 2*(R₀+16*v) ≤ R₂*x^2*z^2 →
      e ≤ θ → e ≤ v → e ≤ α → 2*θ ≤ α/4 → 2*θ ≤ min η (1/2)/2 →
      Admissible (8*r) W → Frame r (pieces L r) →
      0 < t → t ≤ 8*r → t ≤ 1/100 → 1 ≤ t*L → t < Ascent.inner x z →
      Escort.price I d r t (m*x^4) β ≤ ε^2 →
      extent 1*r ≤ 1/2 → 1 ≤ r*L → τ ≤ t → τ ≤ u → u < Ascent.inner x z →
      s = R*x^2*z^2 → 0 < u → u ≤ 1/100 → u ≤ 14*s → 1 ≤ u*L →
      Beacon.farCost ρ*(x*z)^2*(2*C) ≤ m →
      extent ρ*s ≤ 1/2 → 28*s ≤ 1/4 → 1 ≤ s*L → 2*(R₀+16*v) ≤ ρ*s →
      ∀ {J : Type} [Fintype J] (U : J → Site L → ℝ),
      Receiver.inside (Ascent.inner x z) U → (∑ k, Spectral.mass ψ (U k)) ≤ D*N →
      let f := Axial.core (L:=L) θ τ
      let g := outer (L:=L) θ τ t
      area f ≤ Beacon.slack I d m*x^4*volume L →
      (N:ℝ) ≤ Spectral.mass ψ f + Beacon.slack I d m*x^4*volume L →
      let A₁ := Escort.send d β b i j l W f g U (mul_pos hm (pow_pos p.pos 4)) i f
      let A₂ := Escort.send d β b i j l W f g U (mul_pos hm (pow_pos p.pos 4)) j g
      let σ := Plateau.gate Z₀ (disk L R₀) (disk L (R₀+16*v))
      let F := EdgeMask.arcPart L α B₀ w
      ∃ T₀ T S : Bool → Mirror.Test I L,
        (∀ o y, idle d (T₀ o y)) ∧ (∀ o y v, ‖T₀ o y v‖ ≤ 2*‖v‖) ∧
        (∀ o y, idle d (T o y)) ∧ (∀ o y v, ‖T o y v‖ ≤ 1*‖v‖) ∧
        (∀ o y, idle d (S o y)) ∧ (∀ o y v, ‖S o y v‖ ≤ 3*ε*‖v‖) ∧
        (∀ w', Sill.target σ d w' (T+S) ψ =
          Sill.target σ d w' (applyTo (A₁+A₂) T₀) ψ) ∧
        3*N ≤ 4*readout d T f f ψ + (1+27*ε)*x^4*volume L ∧
        w*(max (|Sill.target σ d F (T+S) ψ|-4*a*x^4*volume L) 0)^2 ≤
          (rate d ξ c (1+ξ) (Tariff.price ξ ξ)*(((1+15*ε)*x^4*volume L+N)/(4*x^4)) +
            2*a*volume L)*Truncated.band (γ^2) ψ := by
  have hb := Tariff.price_pos hξ hξ.le
  obtain ⟨η,hη,hfar⟩ := Conduit.far I hα hα' hc (by linarith only [hC]) hC₁ hC₂ hC₃ hC₄ hC₅
    hh hC₆ hR₁ hκ hκ' hξ hξ' hγ hγ' hd ha (by positivity) hsmall hB hΛ hcut htune
  refine ⟨η,hη,?_⟩
  filter_upwards [hfar] with z hf x p L L₀ hL hS
  intro w e u τ hw' h₀ hm₀ hi hγ₀ hΛ₀ N ψ hψ hn hk Y Z₀ W R₀ v r s θ t
    he hY hv hD₀ hR' he₁ he₂ he₃ he₄ he₅ he₆ hθ' hθ₀ hw hz ht htr ht' htL ht₀
    hcost hr hl hτ hτ' hu hs hu₀ hu₁ hus hl₀ hprice hr' hs' hls hqs J _ U hU hM
    f g harea hg A₁ A₂ σ F
  let Q := Tariff.high α B₀ w (disk L R₀) (disk L (R₀+16*v)) (Ray.offset L δ x z) F
  have hpos : 0 < e := by linarith only [he.1]
  have hθ := hpos.trans_le he₄
  have hθ₁ : 2*θ ≤ 1/4 := by linarith only [hθ',hα']
  have hB₀ := zero_lt_one.trans_le hB
  obtain ⟨_,_,hQ,hq,hq'⟩ := Tariff.budget hα hα' hB₀ hξ hξ.le htune p.width_pos hw' h₀ hm₀
    hv hR' (EdgeMask.supported L hα B₀ w) hi
  have hqa (o : Bool) (k : Site L) : ∑ j, (Q o j k)^2 ≤ C/2 :=
    (hq' o k).trans (by gcongr)
  have hN : Narrow r (bothAxes Q) := by
    rw [←one_mul r]
    exact Axial.tariff (by linarith only [hD₀,hY.1,hv.wide,hv.frame.1] :
      2*(R₀+16*v) ≤ 1*r) _ _ _ _ _
  have hqs' : Narrow (ρ*s) (bothAxes Q) := Axial.tariff hqs _ _ _ _ _
  let V := bank d x z i₀ i₁ i₂ i₃ (clip (pieces L s) θ τ)
    (parts (pieces L s) (scarf θ τ u β₀)) (Roving.grid (pieces L r) Q) f
    (pow_pos p.pos 4) (mul_pos hm (pow_pos p.pos 4))
  obtain ⟨hi₀,hb₀,hi₁,hb₁,hal,hSi,hSb,hVi,hVr,hV₁,hV₂,hcap,hsg⟩ :=
    provision (Q₀:=Q) p hψ hn hd hd' hp hw hz ht htr ht' htL hβ hm hm' hε hε' hcost hr hl
      hN hb.le hq hQ hU ht₀ hθ hθ₁ hτ hτ' hu hβ₀ hY hs rfl hu₀ hu₁ hus hl₀ hR hD hsm hM harea
      hg hk hH rfl h₁ (by linarith only [hC] : 0 ≤ C) hprice hρ hr' hs' hls hqs' hqa
  refine ⟨_,_,_,hi₀,hb₀,hi₁,hb₁,hSi,hSb,?_,hsg,?_⟩
  · have hs₀ (k : Site L) (hu : σ k ≠ 0) : gap k 0 ≤ 2*(4*r) := by
      have he₀ : gap k 0 ≤ 3*(R₀+16*v) :=
        le_of_not_gt fun h => hu ((Plateau.values hv).2.2 _ h)
      linarith only [he₀,hD₀,hY.1,hz.1]
    exact fun w' => raw hp.first hp.second hw hz hs₀ d β b f g U
      (mul_pos hm (pow_pos p.pos 4)) (pieces L s) θ τ u V w' ψ
  have hc₀ := rate_bound hd hξ hc (le_add_of_nonneg_right hξ.le) hb.le
  have hc₁ := (mul_nonneg (zero_lt_one.trans hd).le hb.le).trans hc₀
  have hb₂ : 0 ≤ Truncated.band (γ^2) ψ :=
    sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hx := p.pos
  have hf₀ := hf x p L hL hS hw' h₀ hm₀ hi hγ₀ hΛ₀ hψ hn hk he hY hv
    (Roving.plateau hz hw) (by linarith only [hD₀,hz.1]) hR' he₁ he₂ he₃ he₄ he₅ he₆ hθ' hθ₀ i₀ i₁ i₂ τ
    (carry A₁ V) (carry A₂ V) hi₁ hb₁ hal hSi hSb hVi hVr
    (fun y v => (hV₁ y v).trans (by gcongr)) (fun y v => (hV₂ y v).trans (by gcongr))
  exact hf₀.trans (mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left
    ((le_div_iff₀' (by positivity : 0 < 4*x^4)).mpr hcap) hc₁) le_rfl) hb₂)

end Twin
end Moat
