module

public import Moat.Escort

/-! # Weighted normal ordering with arbitrary carrier multiplicity
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Escort
open Moat.Chords Moat.Shear Moat.Spectral Moat.Ascent Moat.Pane
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}

open Moat.Cloud Moat.Axial Moat.Receiver Moat.Mirror
variable {x z H δ w m β u c b : ℝ} {N : ℕ} {ψ : Wave (Site L)} {Z : Finset (Site L)}
    {Q : Bool → J → Site L → ℝ} {e : Bool → Site L → ℝ}
    {θ : ℝ} {I : Type} [Fintype I] [Nonempty I] {i₀ i₁ i₂ i₃ : I}
open Moat.Dual Moat.LocalTest
variable {y : Site L} {o : Bool} {K : Type} [Fintype K]
    {V : Site L → Bool × K → Op I (Site L)} {P : Bool → K → Site L → ℝ}
    {E : Type} [Fintype E] {F : Bool × K → Site L → ℝ}
    {g : Site L → ℝ} {a s : ℝ}
open Moat.Aperture Moat.Across
variable {y₀ y₁ : Site L} {Y W : Finset (Site L)} {f : Site L → ℝ}
    {F₀ : K → Site L → ℝ} {R D : ℝ}
open Moat.Localized
variable {X : Type} [Fintype X]
    {v₀ : J → Site L → Wave (Space I (Site L))} {G : Site L → E → Space I (Site L) → ℂ}
    {κ : Site L → ℝ} {H₀ : Site L → Space I (Site L) → ℂ}
local notation "𝓚" => Cloud.K W (thick L r)
theorem normal {ι : Type} [Fintype ι] {κ A : ι → ℝ} {M : ι → ι → ℝ}
    (h : Guard.Shield κ A M) (H : ι → X → ℂ) (v : J → ι → Wave X) (hβ : 0 < β)
    (hv : ∀ i, ∑ j, localMass (Guard.list β (M i) H) (v j i) ≤ b) :
    ∑ j, ∑ i, ∑ l, |κ i| * |κ l| * ‖lower (H l) (v j i)‖^2 ≤ (∑ i, A i)/β^2*b := by
  rw [sum_comm,sum_div,sum_mul]
  refine sum_le_sum fun i _ => ?_
  refine (sum_le_sum (fun j _ => sum_le_sum fun l _ => mul_le_mul_of_nonneg_right
    (h.2 i l) (sq_nonneg ‖lower (H l) (v j i)‖))).trans ?_
  have he := hv i
  simp only [Guard.list_mass,←mul_sum] at he
  simp only [mul_assoc,←mul_sum]
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left he (h.1 i)]

theorem created (hd : 1 < d) (i : I) (h : Admissible r W)
    (ht : 0 < t) (htr : t ≤ r) (ht' : t ≤ 1/100) (hl : 1 ≤ t*L)
    (hg : ∀ k, |g k| ≤ 1) (he : ∀ k, g k ≠ 0 → k ∈ shell L t)
    (hβ : 0 < β) (ha : 0 < a) (hb : 0 ≤ b)
    (hv : ∀ y, ∑ j, ‖v₀ j y‖^2 ≤ b/a)
    (hm : ∀ y, ∑ j, localMass (Guard.list β (Cloud.M W y) (Axial.field d i g)) (v₀ j y) ≤ b)
    (x : Site L) :
    (∑ j, ‖∑ y, (𝓚 x y:ℂ) • raise (Axial.field d i g y) (v₀ j y)‖^2) ≤
      (Mirror.fee I d*(96*r*t*4000000)/a+4000000^3/β^2)*b := by
  have hY : Reflects (thick L r) := disk_reflects _ _
  have hs := Cloud.shield h.1 hY h.2.1 (Cloud.covers (ht.trans_le htr) h.2.2.1)
    (by norm_num) h.2.2.2 x
  have hn := normal hs (Axial.field d i g) v₀ hβ hm
  rw [axial_sum h.2.1] at hn
  refine (sum_le_sum (fun j _ => Guard.weighted_create (𝓚 x) (Axial.field d i g)
    (v₀ j))).trans ?_
  rw [sum_add_distrib,add_mul]
  exact add_le_add ((cost_le hd i h ht htr ht' hl hg he (by positivity) hv x).trans_eq
    (by ring)) hn

end Escort
end Moat
