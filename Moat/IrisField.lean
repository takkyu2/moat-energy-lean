module

public import Moat.OnyxBulk
public import Moat.VaneCenter
public import Moat.FacetConcentration

/-! # Restriction of the incoming tip to its populated portion
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Iris
open Moat.Chords Moat.Cloud Moat.Aperture Moat.Spectral Moat.Pane Moat.Axial
open Moat.Receiver Moat.Mirror Moat.Sieve
variable {L N : ℕ} [NeZero L] {I : Type} [Fintype I] [Nonempty I] {i : I}
    {x y z k l p q : Site L} {r t s θ α d a b R D : ℝ} {Z Y W : Finset (Site L)}
    {f g σ : Site L → ℝ} {o : Bool} {ψ : Wave (Site L)}
    {T : Mirror.Test I L} {V : Site L → Bool × Label L → Op I (Site L)}
local notation "𝑉" => volume L
local notation "𝒘" => record I d ψ
local notation "𝛘" => Screen.χ W s
local notation "𝒫" => Axial.clip Z θ t
local notation "𝑿" => Wave (Space I (Site L))


open Moat.Onyx Moat.Shear Moat.EdgeMask

variable {S : Finset (Site L)} {δ h : ℝ}

omit [Nonempty I] in
theorem split (d : ℝ) (S : Finset (Site L)) (f σ : Site L → ℝ)
    (T : Mirror.Test I L) (ψ : Wave (Site L)) (k : Site L) :
    fourier (Onyx.signal d f σ T ψ) k - fourier (Onyx.signal d (cut S f) σ T ψ) k =
    fourier (Onyx.signal d (cut (univ \ S) f) σ T ψ) k := by
  rw [Onyx.pass,Onyx.pass,Onyx.pass,←sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p ∈ S <;> simp [cut,hp,Onyx.lift,fourier]

theorem left_mass (hd : 1 < d) (hT : ∀ y v, ‖T y v‖ ≤ ‖v‖) (hσ : Sieve.Bounded σ)
    (hf : Across.UnitMask f) (S : Finset (Site L)) (ψ : Wave (Site L)) :
    ∑ k, ‖fourier (Onyx.signal d (cut S f) σ T ψ) k‖^2 ≤ 4000000^2*occ ψ S := by
  have he : Spectral.mass ψ (cut S f) ≤ occ ψ S := by
    rw [Spectral.mass,occ,←sum_subset (subset_univ S) (f:=fun k =>
      (cut S f k)^2*‖mode k ψ‖^2) (by intro k _ hk; simp [cut,hk])]
    exact sum_le_sum fun k hk => mul_le_of_le_one_left (sq_nonneg _)
      (by rw [cut,ite_eq_left hk]; exact pow_le_one₀ (hf k).1 (hf k).2)
  rw [parseval]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity))
  rw [←Onyx.mass I hd,mul_sum]
  refine sum_le_sum fun x _ => ?_
  have hh := Sieve.filter_bound (b:=1) hσ (fun y v => (hT y v).trans_eq (one_mul _).symm)
    x (Onyx.legs I d (cut S f) ψ x)
  rw [mul_one] at hh
  rw [←mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hh 2

theorem tilt (hθ : 0 < θ) (hθ' : 2*θ ≤ 1/4) (ht : t ≤ 1/4)
    (hd : 0 < δ) (hh : h ≤ δ^2) (hs : 20*δ ≤ θ)
    (hp : p ∈ edges L (16*δ^2) h) (hf : Axial.cap θ t o p ≠ 0) :
    jac o p ≤ 20*δ := by
  obtain ⟨_,i,hi⟩ := Vane.near_tip hd hh hp
  have he : Axial.cap θ t i p = 1 := by
    rw [Axial.cap,cut,ite_eq_left (mem_shell.mpr (cap_live hθ hf).1),tip_core hθ (hi.trans hs)]
  have hio : i = o := by
    have hj := cap_disjoint hθ hθ' ht p
    cases i <;> cases o <;> simp_all
  exact hio ▸ hi

omit [Nonempty I] in
theorem inside (hθ : 0 < θ) (hθ' : 2*θ ≤ 1/4) (ht : t ≤ 1/4)
    (hd : 0 < δ) (hh : h ≤ δ^2) (hs : 20*δ ≤ θ)
    (hσ : ∀ k, R < gap k 0 → σ k = 0)
    (hv : fourier (Onyx.signal d (cut (edges L (16*δ^2) h) (Axial.cap θ t o)) σ T ψ) k ≠ 0) :
    height k ≤ t+2*R ∧ jac o k ≤ 20*δ+2*R := by
  obtain ⟨p,hp,hq⟩ := Onyx.support hv
  rw [cut] at hp
  split at hp
  next ha =>
    have h₁ := (cap_live hθ hp).1
    have h₂ := tilt hθ hθ' ht hd hh hs ha hp
    have he : gap (k-p) 0 ≤ R := le_of_not_gt fun hu => hq (hσ _ hu)
    have hm := gap_shift (k-p) 0 p
    rw [sub_add_cancel,zero_add] at hm
    have hu : |Tariff.band k-Tariff.band p| ≤ 2*R :=
      (Tariff.shift k p).trans (hm.trans (mul_le_mul_of_nonneg_left he (by norm_num)))
    change |Tariff.band p| ≤ t at h₁
    change |Tariff.band k| ≤ _ ∧ _
    exact ⟨by linarith only [abs_sub_abs_le_abs_sub (Tariff.band k) (Tariff.band p),hu,h₁],
      by linarith only [(Shear.perturb o p k).1,h₂,hm,he]⟩
  contradiction

end Iris
end Moat
