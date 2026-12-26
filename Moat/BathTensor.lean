module

public import Moat.BathTrace

/-! # Products of finite Fock cores and actions on each factor
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Bath
variable {X Y Z I : Type} [Fintype Y] [Fintype Z] [Fintype I]
    {L N M : ℕ} [NeZero L] {u : Repulsion} {n μ U : ℝ}
    {ψ φ : Wave (Site L)}


def tensor : Wave X →ₗ[ℂ] Wave Y →ₗ[ℂ] Wave (X ⊕ Y) where
  toFun χ := {
    toFun ξ := Finsupp.ofSupportFinite
      (fun m : Occ (X ⊕ Y) => χ (fun x => m (.inl x)) * ξ (ancilla m)) (by
        refine (((χ.support ×ˢ ξ.support).image (fun p => Sum.elim p.1 p.2)).finite_toSet).subset ?_
        intro m hm
        refine mem_image.mpr ⟨(fun x => m (.inl x),ancilla m),?_,?_⟩
        · exact mem_product.mpr ⟨Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul hm),
            Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hm)⟩
        · ext i; cases i <;> rfl)
    map_add' ξ η := by ext; simp [Finsupp.ofSupportFinite_coe,mul_add]
    map_smul' c ξ := by ext; simp [Finsupp.ofSupportFinite_coe,mul_left_comm] }
  map_add' χ φ := by ext; simp [Finsupp.ofSupportFinite_coe,add_mul]
  map_smul' c χ := by ext; simp [Finsupp.ofSupportFinite_coe,mul_assoc]

variable (χ : Wave X) (ξ : Wave Y)

omit [Fintype Y] in
theorem tensor_apply (m : Occ (X ⊕ Y)) :
    tensor χ ξ m = χ (fun x => m (.inl x)) * ξ (ancilla m) := rfl

omit [Fintype Y] in
theorem trace_tensor (r : Occ Y) : trace r (tensor χ ξ) = ξ r • χ := by
  ext m
  rw [trace_apply,tensor_apply,Finsupp.smul_apply,smul_eq_mul,mul_comm]
  rfl

theorem tensor_norm : ‖tensor χ ξ‖ = ‖χ‖ * ‖ξ‖ := by
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [←sum_on ξ.support _ (by
      intro r hr
      rw [trace_tensor,Finsupp.notMem_support_iff.mp hr,zero_smul]),
    mul_pow,norm_ket_sq ξ,mul_sum]
  exact sum_congr rfl fun r _ => by rw [trace_tensor,norm_smul,mul_pow,mul_comm]

omit [Fintype Y] in
theorem ann_left (x : X) : ann (.inl x) (tensor χ ξ) = tensor (ann x χ) ξ := by
  ext m
  rw [ann_apply,tensor_apply,tensor_apply,ann_apply]
  have hx : (fun i => (m+atom (Sum.inl x) : Occ (X ⊕ Y)) (Sum.inl i)) = (fun i => m (.inl i))+atom x := by
    ext i; simp [atom]
  have hy : ancilla (m+atom (.inl x)) = ancilla m := by ext i; simp [ancilla,atom]
  rw [hx,hy,mul_assoc]

omit [Fintype Y] in
theorem ann_right (y : Y) : ann (.inr y) (tensor χ ξ) = tensor χ (ann y ξ) := by
  ext m
  rw [ann_apply,tensor_apply,tensor_apply,ann_apply]
  have hx : (fun i => (m+atom (Sum.inr y) : Occ (X ⊕ Y)) (Sum.inl i)) = (fun i => m (.inl i)) := by
    ext i; simp [atom]
  have hy : ancilla (m+atom (.inr y)) = ancilla m + atom y := by ext i; simp [ancilla,atom]
  rw [hx,hy,mul_left_comm]
  rfl

end Bath
end Moat
