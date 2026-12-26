module

public import Moat.WillowRate

/-! # Finite-volume lower bound without any auxiliary operators in the hypotheses
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Willow
open Moat.Twin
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
set_option maxHeartbeats 1500000 in
theorem band (hp : Scheme i₀ i₁ i₂ i₃ i j l)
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
    (hB₂ : 0 ≤ B) (hsm : 4*(m+β^2*m+b^2*(2*(12*B))) ≤ ε^2)
    (hH : 1 ≤ H) (h₁ : Beacon.startCost*(2*β₀^2)*(C₀^2/H^2) ≤ m) (hρ : 0 ≤ ρ)
    (hb : 0 < b) (hfit : Fit D d ξ c ε a) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ z : ℝ in atTop, ∀ x, (p : Zone x z) → ∀ (L : ℕ) [NeZero L],
      1 ≤ x^3/z * L → Atlas.step L ≤ η * Ascent.inner x z →
      let w := Ascent.width x z
      let e := κ*x^2*z^2
      let u := Λ*w
      let τ := Crest.depth H x z
      w ≤ τ₀ → Atlas.step L ≤ w → 4*Atlas.step L ≤ ρ₀*w →
      B₀*w < Ascent.inner x z → B₀*w ≤ γ → u ≤ e/4 →
      ∀ {N : ℕ} {ψ : Wave (Site L)}, State .hard N ψ →
      (1-ε)*x^4*volume L ≤ N → (N:ℝ) ≤ (1+ε)*x^4*volume L →
      kinetic ψ ≤ C₀^2*(x^10/z^2)*volume L →
      ∀ {Y W : Finset (Site L)} {R₀ v r s θ t : ℝ},
      Pane.Frame (e/16) Y → Pane.Frame s (pieces L s) → Plateau.Window v R₀ ξ (pieces L v) →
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
      let f := Axial.core (L:=L) θ τ
      area f ≤ Beacon.slack I d m*x^4*volume L →
      (N:ℝ) ≤ Spectral.mass ψ f + Beacon.slack I d m*x^4*volume L →
      ∀ {j₀ j₁ n : ℕ} {δ₁ A h μ : ℝ},
      Thicket.Grid θ α n → n ≤ j₁ →
      Meadow.Region L N j₀ δ₁ θ A τ v (R₀+16*v) →
      Dew.Range L N j₁ h v θ w t α μ → kinetic ψ ≤ h^2*N →
      ((disk L (R₀+16*v)).card:ℝ) ≤ B*(pieces L v).card →
      v < Ascent.inner x z → 100*(R₀+16*v) ≤ 8*θ →
      1 ≤ B₀*w*L → (N:ℝ) ≤ B₀*w*volume L → B₀*w ≤ v →
      Meadow.rate ψ N j₀ δ₁ θ A τ v (B₀*w) ≤ a*x^4*volume L →
      4*10^165*Dew.factor I d b B (2/m)*(h*μ*volume L) ≤ a*x^4*volume L →
      D*(x^10/z^2)*volume L ≤ Truncated.band (γ^2) ψ := by
  obtain ⟨η,hη,hfar⟩ := Twin.far hp hα hα' hc hd hd' hC hC₁ hC₂ hC₃ hC₄ hC₅ hh hC₆ hC₇ hR₁ hκ hκ' hξ hξ'
    hγ hγ' ha hsmall hB hΛ hcut htune hβ hm hm' hε hε' hβ₀ hR (mul_nonneg (by norm_num) hB₂) hsm hH h₁ hρ
  refine ⟨η,hη,?_⟩
  filter_upwards [hfar] with z hf x p L L₀ hL hS
  intro w e u τ hw' h₀ hm₀ hi hγ₀ hΛ₀ N ψ hψ hn₁ hn₂ hk Y W R₀ v r s θ t
    he hY hv hD₀ hR' he₁ he₂ he₃ he₄ he₅ he₆ hθ' hθ₀ hw hz ht htr ht' htL ht₀
    hcost hr hl hτ hτ' hu hs hu₀ hu₁ hus hl₀ hprice hr' hs' hls hqs
    f harea hg j₀ j₁ n δ₁ A h μ hgrid hnj hregion hscale hke hcard hvi hgap
    hwL hnB hBv hM hnear
  have hV := volume_pos L
  have hx := p.pos
  have hn : (N:ℝ) ≤ 2*x^4*volume L := hn₂.trans (by gcongr;linarith)
  let U := Thicket.list (pieces L v) (disk L R₀) (disk L (R₀+16*v)) θ α v w n
  have hU := Thicket.inside hgrid hv.frame.1 hvi (pieces L v) (disk L R₀)
    (disk L (R₀+16*v)) w
  have hmass := Thicket.load hψ hgrid.pos hv.frame.pos hv.pos hcard hB₂ α v w n
  obtain ⟨T₀,T,S,hi₀,ht₁,hi₁,ht₂,hi₂,ht₃,eq,hread,hbound⟩ :=
    hf x p L hL hS hw' h₀ hm₀ hi hγ₀ hΛ₀ hψ hn hk he hY hv hD₀ hR' he₁ he₂ he₃ he₄ he₅ he₆
      hθ' hθ₀ hw hz ht htr ht' htL ht₀ hcost hr hl hτ hτ' hu hs hu₀ hu₁ hus hl₀ hprice hr' hs'
      hls hqs U hU hmass harea hg
  have hA : area f ≤ x^4*volume L := by
    have hs₀ : Beacon.slack I d m ≤ 1 := (min_le_left ..).trans (hm'.trans hε')
    exact harea.trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (by positivity) hs₀) hV.le)
  have hK : (N:ℝ) ≤ 2/m*(m*x^4)*volume L :=
    hn.trans_eq (by field_simp)
  rw [mul_assoc (1+27*ε)] at hread
  have hlow := witness hv hcard hB₂ hd (mul_pos hm (pow_pos hx 4)) hb hψ hke hscale
    hnj hK hgrid hi₀ ht₁ (β:=β) (i₁:=i) (i₂:=j) (i₃:=l) (W₀:=W) (u:=τ) eq
    hgap hregion (mul_pos (zero_lt_one.trans_le hB) p.width_pos) hwL hnB hBv hε hε'
    (by positivity : 0 ≤ x^4*volume L) (by rwa [←mul_assoc]) (by rwa [←mul_assoc])
    hA hi₁ ht₂ hi₂ ht₃ hread
  exact compare hx p.zpos hε ha hξ hc hfit hn₂ hM hnear hlow hbound

end Willow
end Moat
