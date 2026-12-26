module

public import Moat.Shoal

/-! # Concentration persists for every enlarged starting width
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Shoal
open Moat.Chords Moat.Cloud Moat.Across Moat.Spectral
open Moat.Dual Moat.Aperture Moat.Record Moat.Side Moat.Ascent Moat.Crest
variable {L N j n : ℕ} [NeZero L] {ψ : Wave (Site L)}
    {x z C H M R B δ d h t r θ τ α b a m ε ξ u v w A K μ : ℝ}
local notation "𝑉" => volume L
local notation "𝑆" => (x^4*volume L)
local notation "𝑨" => angular M x z
local notation "𝒆" => angular δ x z
local notation "𝒉" => depth H x z
local notation "𝒘" => Ascent.width x z
local notation "𝒓" => (R*x^2*z^2)


open Moat.LakeTip

theorem covers (hd : 0 < δ) (hd' : 32*δ ≤ d) (hs : d ≤ 1/8000)
    (ht : t ≤ 16*δ^2) (ψ : Wave (Site L)) :
    occ ψ (edges L (16*δ^2) t) ≤ Spectral.mass ψ (Axial.core d t) := by
  have he (k : Site L) (hk : k ∈ edges L (16*δ^2) t) : 1 ≤ Axial.core d t k := by
    have hx : Axial.cap d t true k = innerCut L d t (turn L k) := by
      rw [←Reed.turn_cap]
      rfl
    rw [Axial.core,Fintype.sum_bool,hx]
    rcases tip_covered hd hd' hs ht le_rfl hk with h₀|h₀
    · exact le_add_of_nonneg_of_le (inner_unit _ _ _ _).1 h₀.ge
    exact le_add_of_le_of_nonneg h₀.ge (Axial.cap_unit _ _ _ k).1
  simpa using sum_mass_ge (A:=1) (S:=edges L (16*δ^2) t) ψ
    (fun _ : Unit => Axial.core d t)
    (fun k hk => by simpa using one_le_pow₀ (he k hk) (n:=2))

theorem capture (p : Zone x z) (hH : 1 ≤ H) (hδ : 0 < δ)
    (hd : 32*𝒆 ≤ d) (hd' : d ≤ 128*𝒆) (hs : d ≤ 1/8000) (ht : 𝒉 ≤ 𝒆^2)
    (hm : 288*128*δ*H ≤ m) (hl : 1 ≤ 𝒉*L) :
    area (Axial.core (L:=L) d 𝒉) ≤ m*x^4*𝑉 := by
  have hh := depth_pos p hH
  have hf := Crest.width_pos p hδ
  have he : 𝒆 ≤ d := by linarith only [hf,hd]
  have hx := p.pos
  have hz := p.zpos
  have hv := volume_pos L
  have hc := Axial.area_core (hf.trans_le he) (by linarith only [hs]) hh
    (ht.trans (pow_le_pow_left₀ hf.le he 2)) hl
  have hq : 𝒆*𝒉 = δ*H*x^4 := by rw [angular,depth];field_simp
  refine hc.trans (mul_le_mul_of_nonneg_right ?_ hv.le)
  linarith only [mul_le_mul_of_nonneg_right hm (by positivity : (0:ℝ) ≤ x^4),
    mul_le_mul_of_nonneg_right hd' hh.le,hq]

theorem uniform (hc : 0 < C) (hm : 0 < m) :
    ∀ᶠ H : ℝ in atTop, ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ z : ℝ in atTop,
    ∀ x, Zone x z → ∀ L : ℕ, ∀ [NeZero L], 1 ≤ depth H x z*L →
    ∀ d, 32*angular δ x z ≤ d → d ≤ 128*angular δ x z → d ≤ 1/8000 →
      let f := Axial.core (L:=L) d (depth H x z)
      area f ≤ m*x^4*volume L ∧
      ∀ N (ψ : Wave (Site L)), Low ψ N C x z → (N:ℝ) ≤ Spectral.mass ψ f + m*x^4*volume L := by
  filter_upwards [Crest.tune C hm] with H hH
  have h₀ : Tendsto (fun δ => 288*128*δ*H) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa [ContinuousWithinAt] using
      (show Continuous (fun δ : ℝ => 288*128*δ*H) by fun_prop).continuousWithinAt
        (x:=0) (s:=Set.Ioi (0:ℝ))
  filter_upwards [hH.2,h₀.eventually_lt_const hm] with δ hδ he
  obtain ⟨hd,hd',hf⟩ := hδ
  filter_upwards [Crest.valid hH.1 hd hd',Crest.finite hc hm hH.1 hd hd' hf]
    with z hz hg x p L _ hL d h₁ h₂ hs
  have ht := (hz x p).2.1
  have hh := depth_pos p hH.1
  refine ⟨capture p hH.1 hd h₁ h₂ hs (by linarith only [ht,hh]) he.le hL,?_⟩
  intro N ψ hψ
  exact (hg x p L hL N ψ hψ.hard hψ.count hψ.ke).trans (add_le_add
    (covers (Crest.width_pos p hd) h₁ hs (by linarith only [ht,hh]) ψ) le_rfl)

end Shoal
end Moat
