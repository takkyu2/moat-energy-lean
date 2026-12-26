module

public import Moat.Axial

/-! # A uniform cost for the doubled frame
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Axial
open Moat.Chords Moat.Cloud Moat.Aperture Moat.Spectral
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}
variable {Z Y W : Finset (Site L)} {s ε b : ℝ} {n : ℕ}
open Moat.Pane
variable {x y z i j : Site L} {f g : Site L → ℝ} {X P H : ℝ}

def pair (Z : Finset (Site L)) (p : Site L × Site L) (k : Site L) :=
  entry Z p.1 k * entry Z p.2 k

def scale (Z : Finset (Site L)) := (√(normSq Z))⁻¹ * 16384
def load (Z : Finset (Site L)) := 4000000*(Z.card:ℝ)
def cost : ℝ := 4000000^2*16384^2

theorem single (h : Frame r Z) (hd : 0 < d) (hr : d ≤ r) (hR : 14*r ≤ t) :
    Patchwork.Packet d t (scale Z) (load Z) cost (entry Z) := by
  have hp := pos h
  refine ⟨hd,by unfold scale; positivity,by unfold load; positivity,?_,
    entry_pos Z,?_,?_,fun i => ⟨i,fun k hk => (live h hk).trans hR⟩⟩
  · rw [scale,mul_pow,inv_pow,sq_sqrt hp.le,load,cost]
    field_simp
    linarith only [lower h]
  · intro k
    exact (Patchwork.Sparse.prod (f:=fun i => Pane.kernel Z (k-i)) (h.count k)
      (fun _ => (√(normSq Z))⁻¹))
  · intro i
    exact Plateau.scale (Plateau.regular h hd hr Z 1 i) (by positivity)

theorem double_sum (h : Frame r Z) (k : Site L) :
    ∑ p, (pair Z p k)^2 = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [pair,mul_pow,←mul_sum,exact_sum h,mul_one]

theorem double_cost (h : Frame r Z) (hd : 0 < d) (hr : d ≤ r) (hR : 14*r ≤ t) :
    Patchwork.Packet d t (1024*scale Z*scale Z) (load Z ^ 2) (1024^2*cost^2) (pair Z) := by
  have ht := single h hd hr hR
  have hu := ht.amplitude
  refine ⟨hd,by positivity,sq_nonneg _,?_,fun i k => mul_nonneg (ht.pos i.1 k) (ht.pos i.2 k),
    ?_,fun p => (ht.regular p.1).mul (ht.regular p.2) hd,
    fun i => ⟨i.1,fun _ hk => (live h (left_ne_zero_of_mul hk)).trans hR⟩⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg ht.count (sq_nonneg _)) ht.cost 2) (sq_nonneg _))
    exact le_of_eq (by ring)
  · intro k
    let S := univ.filter fun i => entry Z i k ≠ 0
    have hs : (S.card:ℝ) ≤ load Z := ht.thin k
    have he : univ.filter (fun p => pair Z p k ≠ 0) ⊆ S ×ˢ S := by
      intro p hp
      have hq := (mem_filter.mp hp).2
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,left_ne_zero_of_mul hq⟩,
        mem_filter.mpr ⟨mem_univ _,right_ne_zero_of_mul hq⟩⟩
    refine ((Nat.cast_le (α:=ℝ)).mpr (card_le_card he)).trans ?_
    rw [card_product,Nat.cast_mul,←sq]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hs _

end Axial
end Moat
