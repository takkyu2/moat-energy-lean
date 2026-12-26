module

public import Moat.Transfer

/-! # Resolvent of the sum of occupations of possibly overlapping modes
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace LocalTest
open Moat.Dual

variable {X I : Type} [Fintype X] [Fintype I]

def localMass (f : I → X → ℂ) (φ : Wave X) : ℝ := ∑ i, ‖lower (f i) φ‖^2

def occ (f : I → X → ℂ) : Module.End ℂ (Wave X) :=
  ∑ i, (raise (f i)) ∘ₗ (lower (f i))

def denominator (f : I → X → ℂ) (d : ℝ) : Module.End ℂ (Wave X) :=
  (d:ℂ) • LinearMap.id + occ f

variable (f : I → X → ℂ) (d : ℝ) (φ ψ : Wave X)

theorem mass_nonneg : 0 ≤ localMass f φ := sum_nonneg fun _ _ => sq_nonneg _

theorem occ_apply : occ f φ = ∑ i, raise (f i) (lower (f i) φ) := by
  simp [occ,LinearMap.sum_apply]

theorem occ_right : ⟪φ,occ f ψ⟫_ℂ = ∑ i, ⟪lower (f i) φ,lower (f i) ψ⟫_ℂ := by
  rw [occ_apply,inner_sum]
  exact sum_congr rfl fun _ _ => (lower_adj _ _ _).symm

theorem occ_left : ⟪occ f φ,ψ⟫_ℂ = ∑ i, ⟪lower (f i) φ,lower (f i) ψ⟫_ℂ := by
  rw [occ_apply,sum_inner]
  exact sum_congr rfl fun _ _ => raise_adj _ _ _

theorem occ_mass : (⟪φ,occ f φ⟫_ℂ).re = localMass f φ := by
  simp only [occ_right,Complex.re_sum,inner_norm_sq,localMass]

theorem denom_apply : denominator f d φ = (d:ℂ) • φ + occ f φ := rfl

theorem denom_re :
    (⟪φ,denominator f d φ⟫_ℂ).re = d*‖φ‖^2 + localMass f φ := by
  rw [denom_apply,inner_add_right,inner_smul_right,Complex.add_re,Complex.mul_re,
    Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero,inner_norm_sq,occ_mass]

theorem denom_injective {d : ℝ} (hd : 0 < d) : Function.Injective (denominator f d) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have h := denom_re f d v
  rw [hv,inner_zero_right,Complex.zero_re] at h
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    (nonpos_of_mul_nonpos_right (by linarith only [h,mass_nonneg f v]) hd) (sq_nonneg _)))

theorem denom_sector {d : ℝ} (hd : 0 < d) {N : ℕ} {ψ : Wave X}
    (h : Fixed N ψ) : ∃ v, Fixed N v ∧ denominator f d v = ψ := by
  let S := sector X (.finite 1 one_pos) N
  have hs (v : Wave X) (hv : v ∈ S) : denominator f d v ∈ S := by
    rw [denom_apply,occ_apply]
    refine S.add_mem (S.smul_mem _ hv) (S.sum_mem fun i _ => ?_)
    have hf := ((mem_sector ..).mp hv).1
    cases N with
    | zero =>
      rw [Lift.vac_source hf]
      simp [lower_apply,ann_zero _ (0 : Occ X) rfl]
    | succ n =>
      refine (mem_sector ..).mpr ⟨?_,fits_finite _ _ _⟩
      simpa only [Nat.add_sub_cancel] using (hf.lower (f i)).raise (f i)
  have hinj : Function.Injective ((denominator f d).restrict hs) :=
    fun _ _ he => Subtype.ext (denom_injective f hd (congrArg Subtype.val he))
  have hm : ψ ∈ S := (mem_sector ..).mpr ⟨h, fits_finite _ _ _⟩
  obtain ⟨v,hv⟩ := LinearMap.surjective_of_injective hinj ⟨_,hm⟩
  exact ⟨v.val,((mem_sector ..).mp v.property).1,congrArg Subtype.val hv⟩

theorem denom_bijective {d : ℝ} (hd : 0 < d) : Function.Bijective (denominator f d) := by
  refine ⟨denom_injective f hd,fun v => ?_⟩
  change v ∈ (denominator f d).range
  rw [ket_expansion v]
  refine Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ ?_
  obtain ⟨w,_,hw⟩ := denom_sector f hd (fixed_basis m)
  exact ⟨w,hw⟩

variable {d : ℝ} (hd : 0 < d)

def resolve (f : I → X → ℂ) {d : ℝ} (hd : 0 < d) : Module.End ℂ (Wave X) :=
  (LinearEquiv.ofBijective (denominator f d) (denom_bijective f hd)).symm.toLinearMap

@[simp] theorem solution : denominator f d (resolve f hd ψ) = ψ :=
  (LinearEquiv.ofBijective (denominator f d) (denom_bijective f hd)).apply_symm_apply ψ

theorem denom_square :
    ‖denominator f d φ‖^2 = d^2*‖φ‖^2 + 2*d*localMass f φ + ‖occ f φ‖^2 := by
  rw [denom_apply,norm_add_sq (𝕜 := ℂ),norm_smul,mul_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,inner_smul_left,Complex.conj_ofReal]
  change _ + 2 * (((d:ℂ) * ⟪φ,occ f φ⟫_ℂ).re) + _ = _
  rw [Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero,occ_mass,mul_assoc]

theorem lower_occ (g : X → ℂ) :
    lower g (occ f φ) =
      occ f (lower g φ) + ∑ i, overlap g (f i) • lower (f i) φ := by
  simp only [occ_apply,map_sum,lower_raise,lower_comm g,sum_add_distrib]

theorem lower_denom (g : X → ℂ) :
    lower g (denominator f d φ) =
      denominator f d (lower g φ) + ∑ i, overlap g (f i) • lower (f i) φ := by
  simp only [denom_apply,map_add,map_smul,lower_occ,add_assoc]

theorem resolve_comm {g : X → ℂ} (h : ∀ i, overlap g (f i) = 0) :
    lower g (resolve f hd ψ) = resolve f hd (lower g ψ) := by
  apply denom_injective f hd
  simpa only [h,zero_smul,sum_const_zero,add_zero,solution]
    using (lower_denom f (resolve f hd ψ) g (d := d)).symm

include hd in
theorem mass_charge :
    d*localMass f φ ≤ ‖denominator f d φ‖^2 := by
  rw [denom_square]
  have hd' : 0 ≤ d := hd.le
  linarith only [mul_nonneg hd' (mass_nonneg f φ),sq_nonneg ‖occ f φ‖,mul_nonneg
    (sq_nonneg d) (sq_nonneg ‖φ‖)]

end LocalTest
end Moat
