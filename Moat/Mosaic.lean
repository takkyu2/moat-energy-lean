module

public import Moat.BathTrial

/-! # Independent copies of a finite Fock vector indexed by cells
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Mosaic
open Moat.Bath
variable {X I J : Type} [Fintype I] [Fintype J]
    {L B K : ℕ} [NeZero L] [NeZero B]
    {u v : Wave X} {i j : I} {x y : X} {a b c t n : ℝ}


def configurations (f : I → Wave X) : Finset (Occ (I × X)) :=
  (Fintype.piFinset fun i => (f i).support).map (Equiv.curry I X ℕ).symm.toEmbedding

theorem configurations_iff (f : I → Wave X) (m : Occ (I × X)) :
    m ∈ configurations f ↔ ∀ i, Function.curry m i ∈ (f i).support := by
  simp [configurations,Fintype.mem_piFinset]

def pack (f : I → Wave X) : Wave (I × X) :=
  Finsupp.ofSupportFinite (fun m : Occ (I × X) => ∏ i, f i (Function.curry m i)) (by
    refine (configurations f).finite_toSet.subset ?_
    intro m hm
    rw [mem_coe,configurations_iff]
    intro i
    rw [Finsupp.mem_support_iff]
    exact (prod_ne_zero_iff.mp hm) i (mem_univ _))

theorem pack_apply (f : I → Wave X) (m : Occ (I × X)) :
    pack f m = ∏ i, f i (Function.curry m i) := rfl

theorem pack_support (f : I → Wave X) : (pack f).support = configurations f := by
  ext m
  simp only [Finsupp.mem_support_iff,pack_apply,prod_ne_zero_iff,configurations_iff,
    mem_univ,forall_true_left]

theorem pack_norm (f : I → Wave X) : ‖pack f‖ = ∏ i, ‖f i‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (prod_nonneg fun _ _ => norm_nonneg _)).mp
  rw [norm_ket_sq,pack_support,configurations,sum_map,←prod_pow]
  simp_rw [norm_ket_sq]
  rw [prod_univ_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [pack_apply,norm_prod,←prod_pow]
  rfl

theorem pack_update (f : I → Wave X) (i : I) (v : Wave X) (m : Occ (I × X)) :
    pack (Function.update f i v) m =
      v (Function.curry m i)*∏ j ∈ univ.erase i, f j (Function.curry m j) := by
  rw [pack_apply,←mul_prod_erase _ _ (mem_univ i),Function.update_self]
  exact congrArg (_ * ·) (prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1])

theorem pack_ann (f : I → Wave X) (i : I) (x : X) :
    ann (i,x) (pack f) = pack (Function.update f i (ann x (f i))) := by
  ext m
  rw [ann_apply,pack_apply,pack_update,ann_apply,←mul_prod_erase _ _ (mem_univ i)]
  have ha : Function.curry (m+atom (i,x)) i = Function.curry m i + atom x := by
    ext y
    simp [Function.curry,atom]
  have hb (j : I) (hj : j ≠ i) :
      Function.curry (m+atom (i,x)) j = Function.curry m j := by
    ext y
    simp [Function.curry,atom,hj]
  rw [ha,←mul_assoc]
  exact congrArg (_ * ·) (prod_congr rfl fun j hj => by rw [hb j (mem_erase.mp hj).1])

def copies (I : Type) [Fintype I] (u : Wave X) := pack (fun _ : I => u)

def port (u : Wave X) (i : I) : Wave X →ₗ[ℂ] Wave (I × X) where
  toFun v := pack (Function.update (fun _ => u) i v)
  map_add' v w := by ext; simp only [pack_update,Finsupp.add_apply,add_mul]
  map_smul' a v := by ext; simp only [pack_update,Finsupp.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc]

theorem copies_unit (I : Type) [Fintype I] (hu : ‖u‖ = 1) : ‖copies I u‖ = 1 := by
  simp [copies,pack_norm,hu]

theorem port_norm (hu : ‖u‖ = 1) (i : I) (v : Wave X) : ‖port u i v‖ = ‖v‖ := by
  change ‖pack (Function.update (fun _ => u) i v)‖ = _
  rw [pack_norm,prod_eq_single_of_mem i (mem_univ _) (fun j _ hj => by
    rwa [Function.update_of_ne hj]),Function.update_self]

theorem port_self (u : Wave X) (i : I) : port u i u = copies I u := by
  change pack (Function.update (fun _ => u) i u) = _
  rw [Function.update_eq_self]
  rfl

theorem copies_ann (u : Wave X) (i : I) (x : X) :
    ann (i,x) (copies I u) = port u i (ann x u) :=
  pack_ann (fun _ => u) i x

theorem port_ann (u v : Wave X) (i : I) (x : X) :
    ann (i,x) (port u i v) = port u i (ann x v) := by
  change ann (i,x) (pack (Function.update (fun _ => u) i v)) = _
  rw [pack_ann,Function.update_self,Function.update_idem]
  rfl

theorem off_diag (hu : ‖u‖ = 1) (v : Wave X) (h : i ≠ j) (x : X) :
    ‖ann (i,x) (port u j v)‖ = ‖ann x u‖ * ‖v‖ := by
  change ‖ann (i,x) (pack (Function.update (fun _ => u) j v))‖ = _
  rw [pack_ann,pack_norm,←mul_prod_erase _ _ (mem_univ i),Function.update_self,
    Function.update_of_ne h]
  congr 1
  rw [prod_eq_single_of_mem j (mem_erase.mpr ⟨h.symm,mem_univ _⟩)
    (fun k hk hkj => by rw [Function.update_of_ne (mem_erase.mp hk).1,Function.update_of_ne hkj,hu]),
    Function.update_of_ne h.symm,Function.update_self]

end Mosaic
end Moat
