module

public import Moat.ShellBounds
public import Moat.MossTrial

/-! # The unique smallest Jacobian identifies the shell after symmetrization
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace LogShell

open Moat.Weave Moat.Duet
variable {B N : ℕ} [NeZero B] {Q p q k : Site B} {A T : Kernel B}
    {f b : Site B → ℝ} {P H w x y t a d E : ℝ}

open Scatter

def mark (l u : ℝ) (p q r : Site B) : Prop :=
  l ≤ |horiz q| ∧ |horiz q| ≤ u ∧ jac q < jac p ∧ jac q < jac r

def located (Q : Site B) (l u : ℝ) (T : Kernel B) : Prop :=
  ∀ p q, T p q ≠ 0 → ∃ k ∈ ({p,q,last Q p q} : Set (Site B)),
    (l ≤ |horiz k| ∧ |horiz k| ≤ u) ∧
      ∀ v ∈ ({p,q,last Q p q} : Set (Site B)), v ≠ k → jac k < jac v

omit [NeZero B] in
theorem locate (h : ∀ p q, A p q ≠ 0 → mark x y p q (last Q p q)) :
    located Q x y (sweep Q A) := by
  intro p q h₀
  by_contra hh
  let Z := ({p,q,last Q p q} : Set (Site B))
  have zero (u v : Site B) (he : Z = {u,v,last Q u v}) : A u v = 0 := by
    by_contra hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := h u v hn
    apply hh
    change ∃ k ∈ Z, _ ∧ ∀ z ∈ Z, _
    rw [he]
    refine ⟨v,by simp,⟨h₁,h₂⟩,fun z hz hne => ?_⟩
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl|rfl|rfl
    · exact h₃
    · exact False.elim (hne rfl)
    · exact h₄
  apply h₀
  rw [sweep]
  rw [zero p q rfl,zero q p,zero p (last Q p q),zero (last Q p q) p,
    zero q (last Q p q),zero (last Q p q) q]
  · ring
  all_goals
    simp only [Z,undo,undo',swap Q (last Q p q) p,swap Q q (last Q p q),swap Q q p]
    ext z
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    tauto

omit [NeZero B] in
theorem disjoint (hP : 1 ≤ P) (hH : 0 < H) (hw : 0 < w)
    {i j : Fin N} (hi : located Q (lower P H w i) (upper P H w i) A)
    (hj : located Q (lower P H w j) (upper P H w j) T)
    (ha : A p q ≠ 0) (ht : T p q ≠ 0) : i = j := by
  obtain ⟨u,hu,hs,h₁⟩ := hi p q ha
  obtain ⟨v,hv,hr,h₂⟩ := hj p q ht
  have he : u = v := by
    by_contra hn
    exact (h₁ v hv (Ne.symm hn)).not_ge (h₂ u hu hn).le
  subst v
  exact in_shell_unique hP hH hw hs hr

end LogShell
end Moat
