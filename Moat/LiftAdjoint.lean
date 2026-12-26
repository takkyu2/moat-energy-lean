module

public import Moat.Colors

/-! # Adjoint and contraction of a split across the full algebraic Fock space
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset
open scoped ComplexConjugate InnerProductSpace


namespace Lift
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

def back (e : X → Y → ℂ) (j : Y) (i : X) := conj (e i j)

variable (e : X → Y → ℂ)

omit [Fintype X] [Fintype Y] in
theorem involution : back (back e) = e := by ext; simp [back]

theorem sector_adjoint (n : ℕ) (v : Wave X) (w : Wave Y) :
    ⟪sectorMap e n v,w⟫_ℂ = ⟪v,sectorMap (back e) n w⟫_ℂ := by
  induction n generalizing v w with
  | zero =>
    rw [zero,zero,inner_smul_left,inner_smul_right,inner_basis_left,
      ← inner_conj_symm v (basisKet 0),inner_basis_left,mul_comm]
  | succ n ih =>
    rw [succ,succ,inner_smul_left,inner_smul_right]
    simp only [map_inv₀,map_add,map_one,Complex.conj_natCast,raise_apply,sum_inner,
      inner_smul_left,cre_adj,inner_sum,inner_smul_right,back,starRingEnd_self_apply,ih,← ann_adj]
    rw [sum_comm]

theorem adjoint (v : Wave X) (w : Wave Y) :
    ⟪lift e v,w⟫_ℂ = ⟪v,lift (back e) w⟫_ℂ := by
  rw [ket_expansion v,ket_expansion w]
  simp only [map_sum,map_smul,sum_inner,inner_sum,inner_smul_left,inner_smul_right]
  refine sum_congr rfl fun m _ => congrArg (_ * ·) (sum_congr rfl fun l _ => ?_)
  rw [lift_basis,lift_basis]
  by_cases h : number l = number m
  · rw [sector_adjoint,h]
  · rw [disjoint (fixed _ _ _) (fixed_basis _) h,disjoint (fixed_basis _) (fixed _ _ _) h]

theorem return_inner (v : Wave X) (w : Wave Y) :
    ⟪lift (back e) w,v⟫_ℂ = ⟪w,lift e v⟫_ℂ := by rw [adjoint,involution]

omit [Fintype X] in
theorem inj (v w : Wave X) (h : ∀ u, ⟪v,u⟫_ℂ = ⟪w,u⟫_ℂ) : v = w := by
  ext m
  simpa only [inner_conj_symm,inner_basis_left] using congrArg (conj : ℂ → ℂ) (h (basisKet m))

theorem remove_raise (f : Y → ℂ) (w : Wave Y) :
    lift (back e) (raise f w) = raise (pull e f) (lift (back e) w) := by
  apply inj
  intro v
  rw [return_inner,raise_adj,lift_lower,raise_adj,return_inner]

variable {e}

theorem retract (h : Ortho e) (v : Wave X) : lift (back e) (lift e v) = v := by
  apply inj
  intro w
  rw [return_inner,lift_inner h]

theorem shrink (h : Ortho e) (w : Wave Y) : ‖lift (back e) w‖ ≤ ‖w‖ := by
  have he := (Complex.re_le_norm ⟪lift (back e) w,lift (back e) w⟫_ℂ)
  rw [inner_norm_sq,return_inner] at he
  have ht := he.trans (norm_inner_le_norm ..)
  rw [isometry h] at ht
  nlinarith only [ht,norm_nonneg w]

theorem pull_back (e : X → Y → ℂ) (f : X → ℂ) (g : Y → ℂ) :
    overlap (pull (back e) f) g = overlap f (pull e g) := by
  simp only [overlap,pull,back,starRingEnd_self_apply,sum_mul,map_sum,map_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem roundtrip (h : Ortho e) (f : X → ℂ) : pull e (pull (back e) f) = f := by
  funext i
  rw [pull,pull_back]
  rw [overlap]
  simp [pull,h _ _]

theorem embed_lower (h : Ortho e) (v : Wave X) (f : X → ℂ) :
    lower (pull (back e) f) (lift e v) = lift e (lower f v) := by
  rw [lift_lower,roundtrip h]

theorem embed_raise (e : X → Y → ℂ) (v : Wave X) (f : X → ℂ) :
    lift e (raise f v) = raise (pull (back e) f) (lift e v) := by
  simpa only [involution] using remove_raise (back e) f v

theorem adjoint_lower (h : Ortho e) (v : Wave X) (T : Module.End ℂ (Wave Y))
    (f : X → ℂ) (hf : ∀ w, lower (pull (back e) f) (T w) = T (lower (pull (back e) f) w)) :
    lower f (lift (back e) (T (lift e v))) = lift (back e) (T (lift e (lower f v))) := by
  rw [lift_lower,hf,embed_lower h]

end Lift
end Moat
