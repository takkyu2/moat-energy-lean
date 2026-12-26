module

public import Moat.PatchDrift
public import Moat.JetPatch

/-! # Axis separation, summable coefficients and the exact square weight
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Patchwork
open Moat.Chords Moat.Shear Moat.Fringe
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}
open Moat.Spectral Moat.Dual Moat.Localized Moat.Cloud
variable {I : Type} [Fintype I] {P Q X Y E D : ℝ} {z : Site L}
    {f : I → Site L → ℝ} {g : J → Site L → ℝ}
    {N : ℕ} {σ : Repulsion} {ψ : Wave (Site L)} {S R : Finset (Site L)}
variable {u : Bool → I → Site L → ℝ} {w : Bool → J → Site L → ℝ}
    {M : Family L Unit (Bool × I × J)}

omit [NeZero L] [Fintype I] [Fintype J] in
theorem couple_swap (u : Bool → I → Site L → ℝ) (w : Bool → J → Site L → ℝ)
    (k q : Site L) : couple u w k q = couple u w q k := by
  funext a
  exact add_comm ..

omit [NeZero L] in
theorem sparse_cross {x : Bool → I → ℝ} {y : Bool → J → ℝ}
    (hx : ∀ o, Sparse P (x o)) (hy : ∀ o, Sparse Q (y o)) :
    Sparse (2*P*Q) (fun a : Bool × I × J => x a.1 a.2.1 * y a.1 a.2.2) := by
  have hp := (Nat.cast_nonneg _).trans (hx false)
  unfold Sparse
  rw [←sum_boole, Fintype.sum_prod_type]
  refine (sum_le_sum (g:=fun _ => P*Q) (fun o _ => ?_)).trans_eq ?_
  · rw [sum_boole]
    let S := univ.filter fun i => x o i ≠ 0
    let T := univ.filter fun j => y o j ≠ 0
    have ha : (univ.filter fun a : I × J => x o a.1 * y o a.2 ≠ 0) ⊆ S ×ˢ T :=
      fun a h => mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,left_ne_zero_of_mul (mem_filter.mp h).2⟩,
        mem_filter.mpr ⟨mem_univ _,right_ne_zero_of_mul (mem_filter.mp h).2⟩⟩
    refine le_trans (Nat.cast_le.mpr (card_le_card ha)) ?_
    rw [card_product,Nat.cast_mul]
    exact mul_le_mul (hx o) (hy o) (Nat.cast_nonneg _) hp
  rw [sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat,mul_assoc]

structure Ends (α η A : ℝ) (u : Bool → I → Site L → ℝ)
    (w : Bool → J → Site L → ℝ) : Prop where
  pos : 0 < α
  narrow : η ≤ 1/2
  tip : ∀ o i k, u o i k ≠ 0 → jac o k ≤ α/4 ∧
    jac o k ≤ η ∧ |Chords.c (turn o k).1| ≤ η
  arc : ∀ o j k, w o j k ≠ 0 → ∀ b, α ≤ jac b k
  first : ∀ o k, ∑ i, u o i k ^ 2 ≤ 1
  second : ∀ o q, ∑ j, w o j q ^ 2 ≤ A * π * jac o q

variable (h : Ends α η A u w) {o b : Bool} {i : I} {j : J}
include h

omit [NeZero L] in
theorem Ends.unique (hk : u o i k ≠ 0) {i' : I} (hk' : u b i' k ≠ 0) : o = b := by
  by_contra hn
  have ht : (turn b k).2 = (turn o k).1 := by
    cases b <;> cases o <;> first | rfl | contradiction
  have h₁ := (h.tip o i k hk).2.2.trans h.narrow
  have h₂ := (h.tip b i' k hk').2.1.trans h.narrow
  rw [jac,ht] at h₂
  have hs := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  have hc := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  rw [sq_abs] at hs hc
  linarith only [cs (turn o k).1,hs,hc]

omit [NeZero L] in
theorem Ends.exclusive (hk : u o i k ≠ 0) (b : Bool) (j : J) : w b j k = 0 := by
  by_contra hn
  linarith only [h.pos,(h.tip o i k hk).1,h.arc b j k hn o]

omit [NeZero L] in
theorem Ends.square (hk : u o i k ≠ 0) (q : Site L) :
    ∑ a, (couple u w k q a)^2 ≤ A*π*jac o q := by
  simp only [Fintype.sum_prod_type,couple,h.exclusive hk,mul_zero,add_zero,mul_pow,
    ←mul_sum,←sum_mul]
  rw [sum_eq_single o]
  · exact (mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _) (h.first o k)).trans
      (h.second o q)
  · intro b _ hn
    have he : ∀ j, u b j k = 0 := fun j => not_ne_iff.mp fun hx => hn (h.unique hk hx).symm
    simp [he]
  simp

omit [NeZero L] in
theorem Ends.facing (hk : u o i k * w o j q ≠ 0) : Faces α η A (couple u w) k q := by
  have hx := left_ne_zero_of_mul hk
  obtain ⟨ht,hh,hc⟩ := h.tip _ _ _ hx
  exact ⟨o,k,q,Or.inl ⟨rfl,rfl⟩,ht,hh,hc,h.arc _ _ _ (right_ne_zero_of_mul hk) o,h.square hx q⟩

omit [NeZero L] in
theorem Ends.live (hk : couple u w k q ≠ 0) : Faces α η A (couple u w) k q := by
  obtain ⟨⟨o,i,j⟩,ha⟩ := Function.ne_iff.mp hk
  by_cases hc : u o i k * w o j q = 0
  · have hb : u o i q * w o j k ≠ 0 := by
      intro he
      exact ha (by simp only [couple,hc,he,add_zero,Pi.zero_apply])
    obtain ⟨b,v,l,he,hs⟩ := h.facing hb
    rw [couple_swap _ _ q k] at hs
    exact ⟨b,v,l, he.symm,hs⟩
  exact h.facing hc

end Patchwork
end Moat
