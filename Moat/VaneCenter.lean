module

public import Moat.VaneTips

/-! # The core covers the small four-tip set and has the exact radial shape there
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Vane

open Moat.Chords Moat.Shear Moat.Spectral Moat.Sill Moat.Plateau Moat.Aperture
variable {L : ℕ} [NeZero L] {Z Y W X : Finset (Site L)}
  {k l v q p i j : Site L} {α η A C B d t r a w u s ε b δ e ρ σ : ℝ} {n : ℕ}
  {o : Bool} {m f h g₀ μ : Site L → ℝ} {U : Bool → Site L → ℝ}
local notation "𝒴" => disk L r
local notation "𝒲" => disk L (r+16*s)
local notation "𝒳" => Cloud.part L u
local notation "𝑉" => volume L

open Moat.EdgeMask Moat.Across Moat.Tray
variable {θ h₀ T : ℝ}
local notation "𝚫" => (2*(n:ℝ)*u)

theorem level_congr (ht : ∀ x ∈ X, gap x 0 ≤ u) (he : ∀ p, gap p k ≤ 𝚫 → f p = m p) :
    level X f n k = level X m n k := by
  have hz : level X (fun p => f p - m p) n k = 0 := by
    by_contra hh
    obtain ⟨l,hl,hv⟩ := level_at ht hh
    exact hv (sub_eq_zero.mpr (he l hl))
  simp only [integrate,mul_sub,sum_sub_distrib,sub_eq_zero] at hz
  simpa only [integrate] using hz

theorem tip_eq (ht : ∀ x ∈ X, gap x 0 ≤ u) (hθ : 0 < θ) (hj : jac o k+𝚫 ≤ θ)
    (t : ℝ) : sleeve X n θ t k = radial X n t k := by
  refine level_congr ht ?_
  intro p hp
  have hm : jac o p ≤ θ := by linarith only [hp,hj,(perturb o k p).1]
  cases o <;> simp [rawTip,remote,EdgeMask.away,tip_core hθ hm]

theorem radial_one (hx : 0 < (X.card:ℝ)) (ht : ∀ x ∈ X, gap x 0 ≤ u)
    (hk : height k+𝚫 ≤ t) : radial X n t k = 1 := by
  refine level_same hx ht ?_
  intro p hp
  have he : height p ≤ t := by linarith only [change_g p k,hp,hk]
  exact if_pos (mem_shell.mpr he)

theorem covered (hx : 0 < (X.card:ℝ)) (ht : ∀ x ∈ X, gap x 0 ≤ u) (hθ : 0 < θ)
    (hj : jac o k+𝚫 ≤ θ) (hk : height k+𝚫 ≤ t) : escape X n θ t k = 0 := by
  rw [escape,tip_eq ht hθ hj,radial_one hx ht hk,sub_self]

theorem near_tip (hd : 0 < δ) (hr : h₀ ≤ δ^2) (hk : k ∈ edges L (16*δ^2) h₀) :
    height k ≤ h₀ ∧ ∃ o, jac o k ≤ 20*δ := by
  have h := Axial.includes hd hr hk
  rw [Axial.core] at h
  obtain ⟨o,_,hv⟩ := exists_ne_zero_of_sum_ne_zero (zero_lt_one.trans_le h).ne'
  obtain ⟨hi,hj⟩ := Axial.cap_live (by positivity) hv
  exact ⟨hi,o,by linarith only [hj]⟩

theorem idle (hx : 0 < (X.card:ℝ)) (ht : ∀ x ∈ X, gap x 0 ≤ u) (hθ : 0 < θ)
    (hd : 0 < δ) (hr : h₀ ≤ δ^2) (ha : 20*δ+𝚫 ≤ θ) (hb : h₀+𝚫 ≤ t)
    (hk : escape X n θ t k ≠ 0) : k ∉ edges L (16*δ^2) h₀ := by
  intro hm
  obtain ⟨hi,o,hj⟩ := near_tip hd hr hm
  exact hk (covered hx ht hθ ((add_le_add hj le_rfl).trans ha) ((add_le_add hi le_rfl).trans hb))

theorem far_idle (hf : Tariff.Supported α B w f) (hd : 0 < δ) (hr : h₀ ≤ δ^2)
    (ha : 20*δ < α) (hk : f k ≠ 0) : k ∉ edges L (16*δ^2) h₀ := by
  intro hm
  obtain ⟨_,o,hj⟩ := near_tip hd hr hm
  exact ha.not_ge ((hf.2 k hk).1 o |>.trans hj)

end Vane
end Moat
