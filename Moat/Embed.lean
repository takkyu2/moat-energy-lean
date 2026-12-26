module

public import Moat.Product

/-! # Moving a finite Fock vector into a subset of a larger lattice
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset
open scoped ComplexConjugate InnerProductSpace

variable {X Y : Type} (e : X ↪ Y)

def embedOcc (m : Occ X) : Occ Y := Function.extend e m 0
def embedWave : Wave X →ₗ[ℂ] Wave Y :=
  Finsupp.linearCombination ℂ (fun m => basisKet (embedOcc e m))

@[simp] theorem embed_apply (m : Occ X) (x : X) : embedOcc e m (e x) = m x :=
  e.injective.extend_apply _ _ _

theorem embed_injective : Function.Injective (embedOcc e) := by
  intro m n h
  ext x
  simpa using congrFun h (e x)

theorem embed_local (m : Occ X) : InRegion (Set.range e) (embedOcc e m) :=
  fun y hy => Function.extend_apply' (f := e) m (0 : Occ Y) y hy

@[simp] theorem embed_add (m n : Occ X) :
    embedOcc e (m+n) = embedOcc e m + embedOcc e n := by
  ext y
  by_cases hy : y ∈ Set.range e
  · obtain ⟨x,rfl⟩ := hy; simp
  · simp [embed_local e _ _ hy]

@[simp] theorem embed_atom (x : X) : embedOcc e (atom x) = atom (e x) := by
  ext y
  by_cases hy : y ∈ Set.range e
  · obtain ⟨z,rfl⟩ := hy; rw [embed_apply]; simp [atom]
  · rw [embed_local e _ _ hy, atom_other (fun h => hy ⟨x,h.symm⟩)]

@[simp] theorem embed_basis (m : Occ X) :
    embedWave e (basisKet m) = basisKet (embedOcc e m) := by
  simp only [embedWave,basisKet,Finsupp.linearCombination_single,one_smul]

theorem embed_support (ψ : Wave X) {n : Occ Y} (hn : n ∈ (embedWave e ψ).support) :
    ∃ m ∈ ψ.support, n = embedOcc e m := by
  by_contra! h
  rw [Finsupp.mem_support_iff] at hn
  apply hn
  rw [ket_expansion ψ, map_sum, ← inner_basis_left, inner_sum]
  refine sum_eq_zero fun m hm => ?_
  rw [map_smul, embed_basis, inner_smul_right, inner_basis_left]
  simp [basisKet,(h m hm).symm]

theorem embed_localized (ψ : Wave X) : Localized (Set.range e) (embedWave e ψ) := by
  intro n hn
  obtain ⟨m,_,rfl⟩ := embed_support e ψ hn
  exact embed_local e m

theorem embed_value (ψ : Wave X) (m : Occ X) : embedWave e ψ (embedOcc e m) = ψ m := by
  conv => lhs; rw [ket_expansion ψ, map_sum, ← inner_basis_left]
  simp only [inner_sum, map_smul, inner_smul_right, embed_basis, inner_basis_left]
  simp [basisKet, Finsupp.single_apply, (embed_injective e).eq_iff, mul_ite,
    Finsupp.mem_support_iff]
  exact Eq.symm

theorem embed_inner (ψ φ : Wave X) :
    ⟪embedWave e ψ, embedWave e φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  rw [ket_expansion φ, map_sum, inner_sum, inner_sum]
  simp only [map_smul, embed_basis, inner_smul_right, inner_basis_right, embed_value]

@[simp] theorem embed_norm (ψ : Wave X) : ‖embedWave e ψ‖ = ‖ψ‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), embed_inner, inner_self_eq_norm_sq]

theorem embed_ann (x : X) (ψ : Wave X) :
    ann (e x) (embedWave e ψ) = embedWave e (ann x ψ) := by
  rw [ket_expansion ψ, map_sum, map_sum,map_sum,map_sum]
  refine sum_congr rfl fun m _ => ?_
  simp only [map_smul, embed_basis]
  rcases split_occ x m with h|⟨k,rfl⟩
  · rw [ann_zero x _ h,ann_zero _ _ (by simp [h]),map_zero]
  · rw [embed_add,embed_atom,ann_add_atom,ann_add_atom,map_smul,embed_apply,embed_basis]

variable [Fintype X] [Fintype Y]

@[simp] theorem embed_number (m : Occ X) : number (embedOcc e m) = number m := by
  exact (Fintype.sum_of_injective e e.injective m _ (embed_local e m)
    (fun x => (embed_apply e m x).symm)).symm

theorem embed_state {ψ : Wave X} {N : ℕ} {u : Repulsion} (h : State u N ψ) :
    State u N (embedWave e ψ) := by
  refine ⟨?_, ?_, by rw [embed_norm, h.unit]⟩
  · intro n hn
    obtain ⟨m,hm,rfl⟩ := embed_support e ψ hn
    rw [embed_number, h.fixed _ hm]
  · intro n hn hu y
    obtain ⟨m,hm,rfl⟩ := embed_support e ψ hn
    by_cases hy : y ∈ Set.range e
    · obtain ⟨x,rfl⟩ := hy; rw [embed_apply]; exact h.fits m hm hu x
    · rw [embed_local e _ _ hy]; decide

@[simp] theorem embed_pairs (ψ : Wave X) : pairs (embedWave e ψ) = pairs ψ := by
  symm
  refine Fintype.sum_of_injective e e.injective _ _ (fun y hy => ?_) (fun x => ?_)
  · simp [(embed_localized e ψ).vacant hy]
  · rw [embed_ann,embed_ann,embed_norm]

end Moat
