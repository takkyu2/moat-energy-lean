module

public import Moat.BeaconRoute

/-! # Fourier restriction after summing a whole family of carrier modes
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
theorem spectrum {Y₀ : Type} [NormedAddCommGroup Y₀] [InnerProductSpace ℂ Y₀]
    (h : Admissible r W) (ht : 0 < t) (htr : t ≤ r) (ht' : t ≤ 1/100) (hl : 1 ≤ t*L)
    {v : J → Site L → Y₀} (hb : 0 ≤ b) (hv : ∀ y, ∑ i, ‖v i y‖^2 ≤ b) (x : Site L) :
    ∑ i, ∑ k ∈ shell L t, ‖fourier (fun y => (𝓚 x y:ℂ) • v i y) k‖^2 ≤
      96*r*t*4000000*b := by
  have hr := ht.trans_le htr
  have hy : Reflects (thick L r) := disk_reflects _ _
  have hh := frac_pos h.2.1
  let u (y : Site L) := brick W x y ^ 3 * Moat.kernel (thick L r) x y
  have h₁ : ∑ i, ∑ y, ‖u y • v i y‖^2 ≤ 4000000*frac W*b := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      ((other_cost h.2.1 x (thick L r)).trans h.2.2.2) hb)
    rw [sum_comm,sum_mul]
    simp only [norm_smul,mul_pow,←mul_sum]
    exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hv y) (sq_nonneg _)
  simp_rw [support_product h.1 hy,mul_smul (brick W x _)]
  refine (sum_le_sum (fun i _ => shell_spectrum h.2.1 h.2.2.1 ht htr ht' hl
    (fun y => u y • v i y) x)).trans ?_
  rw [←mul_sum]
  exact (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans_eq (by field_simp)

theorem cost_eq (hd : 1 < d) (i : I) (g κ : Site L → ℝ)
    (v : Site L → Wave (Space I (Site L))) :
    Guard.commBill κ (Axial.field d i g) v =
      Mirror.fee I d * ∑ k, (g k)^2 * ‖fourier (fun y => (κ y:ℂ) • v y) k‖^2 := by
  rw [←energy_packet (fun q => (g q)^2)]
  simp only [Guard.commBill,Axial.field,private_gram hd,Ray.square_packet,energyForm,
    mul_assoc,Complex.re_ofReal_mul,mul_sum]

theorem cost_le (hd : 1 < d) (i : I)
    (h : Admissible r W) (ht : 0 < t) (htr : t ≤ r) (ht' : t ≤ 1/100) (hl : 1 ≤ t*L)
    (hg : ∀ k, |g k| ≤ 1) (he : ∀ k, g k ≠ 0 → k ∈ shell L t)
    (hb : 0 ≤ b) (hv : ∀ y, ∑ j, ‖v₀ j y‖^2 ≤ b) (x : Site L) :
    ∑ j, Guard.commBill (𝓚 x) (Axial.field d i g) (v₀ j) ≤
      Mirror.fee I d*(96*r*t*4000000*b) := by
  simp_rw [cost_eq hd,←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Mirror.fee_pos I hd).le
  refine le_trans ?_ (spectrum h ht htr ht' hl hb hv x)
  refine sum_le_sum fun j _ => ?_
  rw [←sum_subset (subset_univ (shell L t)) (by
    intro k _ hk
    rw [show g k = 0 from by_contra fun hn => hk (he k hn)]
    ring)]
  exact sum_le_sum fun k _ => mul_le_of_le_one_left (sq_nonneg _) (by
    rw [←sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hg k))

end Escort
end Moat
