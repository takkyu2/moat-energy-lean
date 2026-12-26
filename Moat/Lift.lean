module

public import Moat.Shift

/-! # Functorial isometric lift of a one-particle embedding, including every occupation number
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset
open scoped ComplexConjugate InnerProductSpace

namespace Lift
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

/-- Rows specify annihilators in the larger one-particle space. -/
def pull (e : X → Y → ℂ) (f : Y → ℂ) : X → ℂ := fun i => overlap f (e i)

def Ortho (e : X → Y → ℂ) : Prop := ∀ i j, overlap (e i) (e j) = if i = j then 1 else 0

def sectorMap (e : X → Y → ℂ) : ℕ → Wave X →ₗ[ℂ] Wave Y
  | 0 => {
      toFun := fun ψ => ψ 0 • basisKet 0
      map_add' := fun _ _ => by simp [add_smul]
      map_smul' := fun _ _ => by simp [mul_smul] }
  | n+1 => ((n : ℂ)+1)⁻¹ • ∑ i : X, (raise (e i)) ∘ₗ (sectorMap e n) ∘ₗ (ann i)

variable (e : X → Y → ℂ) (N : ℕ) (ψ : Wave X)

@[simp] theorem zero : sectorMap e 0 ψ = ψ 0 • basisKet 0 := rfl

theorem succ :
    sectorMap e (N+1) ψ = ((N : ℂ)+1)⁻¹ • ∑ i, raise (e i) (sectorMap e N (ann i ψ)) := by
  rw [sectorMap]
  simp only [LinearMap.smul_apply,LinearMap.sum_apply,LinearMap.comp_apply]

theorem fixed : Fixed N (sectorMap e N ψ) := by
  induction N generalizing ψ with
  | zero =>
    simp only [zero]
    exact fun m hm => (show Fixed 0 (basisKet (0 : Occ Y)) by
      simpa only [number_zero] using fixed_basis (0 : Occ Y)) m (Finsupp.support_smul hm)
  | succ n ih =>
    rw [succ]
    let S := Finsupp.supported ℂ ℂ {m : Occ Y | number m = n+1}
    exact S.smul_mem _ (S.sum_mem (fun i _ => (ih (ann i ψ)).raise (e i)))

theorem lower_ann (f : X → ℂ) (i : X) (φ : Wave X) :
    lower f (ann i φ) = ann i (lower f φ) := by
  simp only [lower_apply,map_sum,map_smul,ann_comm i]

theorem annihilate (f : Y → ℂ) :
    lower f (sectorMap e (N+1) ψ) = sectorMap e N (lower (pull e f) ψ) := by
  induction N generalizing ψ with
  | zero =>
    rw [succ,map_smul,map_sum]
    simp only [lower_raise,sum_add_distrib]
    have h0 (φ : Wave X) : lower f (sectorMap e 0 φ) = 0 := by
      simp [zero,lower_apply,ann_zero _ (0 : Occ Y) rfl]
    simp only [h0,map_zero,sum_const_zero,zero_add,Nat.cast_zero,inv_one,one_smul]
    simp only [lower_apply,pull,map_sum,map_smul]
  | succ n ih =>
    rw [succ,map_smul,map_sum]
    simp only [lower_raise,sum_add_distrib,ih,lower_ann]
    have hs : ∑ i, overlap f (e i) • sectorMap e (n+1) (ann i ψ) =
        sectorMap e (n+1) (lower (pull e f) ψ) := by simp only [lower_apply,pull,map_sum,map_smul]
    rw [hs,succ e n (lower _ ψ)]
    have hx : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
    have hy : ((n+1:ℕ):ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (n+1))
    rw [inv_smul_eq_iff₀ hy,smul_smul,Nat.cast_add,Nat.cast_one,add_mul,mul_inv_cancel₀ hx,
      one_mul,add_smul,one_smul]

theorem Ortho.pull {e : X → Y → ℂ} (h : Ortho e) (x : X) :
    lower (Lift.pull e (e x)) ψ = ann x ψ := by
  simp [lower_apply,Lift.pull,h _ _,ite_smul]

theorem vac_source {φ : Wave X} (h : Fixed 0 φ) : φ = φ 0 • basisKet 0 := by
  ext m
  by_cases hm : m = 0
  · subst m; simp [basisKet]
  · have h0 : φ m = 0 := by
      by_contra hn
      have he := h m (Finsupp.mem_support_iff.mpr hn)
      apply hm
      ext i
      simpa [he] using count_le_number m i
    simp [basisKet,h0,Ne.symm hm]

theorem euler {N : ℕ} {φ : Wave X} (h : Fixed N φ) :
    ∑ i, cre i (ann i φ) = (N:ℂ) • φ := by
  ext m
  simp only [Finsupp.finsetSum_apply,cre_ann_apply,←sum_mul,Finsupp.smul_apply,smul_eq_mul]
  by_cases hm : m ∈ φ.support
  · rw [←h m hm,number,Nat.cast_sum]
  · simp [Finsupp.notMem_support_iff.mp hm]

theorem sector_inner {e : X → Y → ℂ} (he : Ortho e) {N : ℕ} {φ χ : Wave X}
    (h : Fixed N φ) (k : Fixed N χ) :
    ⟪sectorMap e N φ,sectorMap e N χ⟫_ℂ = ⟪φ,χ⟫_ℂ := by
  induction N generalizing φ χ with
  | zero =>
    rw [zero,zero]
    conv => rhs;rw [vac_source h,vac_source k]
    simp only [inner_smul_left,inner_smul_right,inner_basis_left]
    simp [basisKet]
  | succ n ih =>
    rw [succ,inner_smul_left,sum_inner]
    have ha (x : X) : Fixed n (ann x φ) := by simpa using h.ann x
    have hb (x : X) : Fixed n (ann x χ) := by simpa using k.ann x
    simp only [raise_adj,annihilate,he.pull,fun i => ih (ha i) (hb i),ann_adj,←inner_sum,
      euler k,inner_smul_right,map_inv₀,map_add,map_one,Complex.conj_natCast,Nat.cast_add,Nat.cast_one]
    exact inv_mul_cancel_left₀ (by exact_mod_cast Nat.succ_ne_zero n) _

theorem norm {e : X → Y → ℂ} (he : Ortho e) {N : ℕ} {φ : Wave X} (h : Fixed N φ) :
    ‖sectorMap e N φ‖ = ‖φ‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [←inner_norm_sq,sector_inner he h h,inner_norm_sq]

theorem disjoint {M N : ℕ} {φ χ : Wave X} (h : Fixed M φ) (k : Fixed N χ) (hne : M ≠ N) :
    ⟪φ,χ⟫_ℂ = 0 := by
  rw [inner_ket,pairing]
  refine sum_eq_zero fun m hm => ?_
  have hz : m ∉ φ.support := fun hp => hne ((h m hp).symm.trans (k m hm))
  simp [Finsupp.notMem_support_iff.mp hz]

/-- The second quantization, defined simultaneously on every finite sector. -/
def lift : Wave X →ₗ[ℂ] Wave Y :=
  Finsupp.linearCombination ℂ (fun m => sectorMap e (number m) (basisKet m))

theorem lift_basis (m : Occ X) :
    lift e (basisKet m) = sectorMap e (number m) (basisKet m) := by
  simp [lift,basisKet]

theorem lift_fixed {φ : Wave X} {N : ℕ} (h : Fixed N φ) :
    lift e φ = sectorMap e N φ := by
  rw [ket_expansion φ,map_sum,map_sum]
  refine sum_congr rfl fun m hm => ?_
  rw [map_smul,lift_basis,h m hm,map_smul]

theorem lift_lower (f : Y → ℂ) :
    lower f (lift e ψ) = lift e (lower (pull e f) ψ) := by
  rw [ket_expansion ψ,map_sum,map_sum,map_sum,map_sum]
  refine sum_congr rfl fun m _ => ?_
  simp only [map_smul]
  have h := fixed_basis m
  rw [lift_fixed e h,lift_fixed e (h.lower _)]
  cases hs : number m with
  | zero =>
    have hm : m = 0 := by ext i; simpa [hs] using count_le_number m i
    subst m
    simp [zero,lower_apply,ann_zero _ (0 : Occ X) rfl,ann_zero _ (0 : Occ Y) rfl]
  | succ n => rw [annihilate,Nat.add_sub_cancel]

theorem lift_inner {e : X → Y → ℂ} (he : Ortho e) (φ χ : Wave X) :
    ⟪lift e φ,lift e χ⟫_ℂ = ⟪φ,χ⟫_ℂ := by
  rw [ket_expansion φ,ket_expansion χ]
  simp only [map_sum,map_smul,sum_inner,inner_sum,inner_smul_left,inner_smul_right]
  refine sum_congr rfl fun k _ => congrArg (_ * ·) (sum_congr rfl fun m _ => ?_)
  rw [lift_basis,lift_basis]
  by_cases h : number m = number k
  · have h' : Fixed (number k) (basisKet m) := h ▸ fixed_basis m
    rw [h,sector_inner he h' (fixed_basis k)]
  · rw [disjoint (fixed _ _ _) (fixed _ _ _) h,disjoint (fixed_basis _) (fixed_basis _) h]

theorem isometry {e : X → Y → ℂ} (he : Ortho e) (φ : Wave X) :
    ‖lift e φ‖ = ‖φ‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [←inner_norm_sq,lift_inner he,inner_norm_sq]

end Lift
end Moat
