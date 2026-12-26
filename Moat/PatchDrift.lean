module

public import Moat.PatchRank

/-! # Removing the one-leg average from a symmetrized product on each of two axes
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
variable {I : Type} [Fintype I] {P Q X Y E h D : ℝ} {z : Site L}
    {f : I → Site L → ℝ} {g : J → Site L → ℝ}
    {N : ℕ} {σ : Repulsion} {ψ : Wave (Site L)} {S R : Finset (Site L)}
variable {u : Bool → I → Site L → ℝ} {w : Bool → J → Site L → ℝ}
    {M : Family L Unit (Bool × I × J)}

def couple (u : Bool → I → Site L → ℝ) (w : Bool → J → Site L → ℝ)
    (k l : Site L) (a : Bool × I × J) :=
  u a.1 a.2.1 k * w a.1 a.2.2 l + u a.1 a.2.1 l * w a.1 a.2.2 k

def block (M : Family L Unit (Bool × I × J)) (o : Bool) : Family L I J :=
  fun y i j => M y () (o,i,j)

def rev (M : Family L I J) : Family L J I := fun y j i => M y i j

theorem block_free (hm : Free M) (o : Bool) : Free (block M o) := by
  refine ⟨fun y φ => ?_,fun y i j => hm.2 y () (o,i,j)⟩
  have hh := hm.1 y φ
  simp only [Fintype.sum_unique,Fintype.sum_prod_type] at hh
  exact (single_le_sum (f:=fun b => ∑ i, ∑ j, ‖M y () (b,i,j) φ‖^2)
    (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ o)).trans hh

def moved (u : Bool → I → Site L → ℝ) (w : Bool → J → Site L → ℝ)
    (z : Site L) : VectorMask L Unit (Bool × I × J) :=
  fun _ a k q => couple u w k q a - couple u w (k+z) q a

theorem moved_eq (ψ : Wave (Site L)) (M : Family L Unit (Bool × I × J))
    (u : Bool → I → Site L → ℝ) (w : Bool → J → Site L → ℝ)
    (z : Site L) (S R : Finset (Site L)) :
    rect (bundle ψ M (moved u w z)) S R =
    ∑ o, (rect (model ψ (block M o) (deltaLeg z (u o)) (w o)) S R +
      rect (model ψ (rev (block M o)) (deltaLeg z (w o)) (u o)) S R) := by
  simp only [rect,bundle,moved,couple,Spectral.model,block,rev,Fintype.sum_unique,
    Fintype.sum_prod_type,rank,deltaLeg,←sum_add_distrib]
  conv => rhs; rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  conv => rhs; rw [sum_comm]
  refine sum_congr rfl fun q _ => sum_congr rfl fun o _ => ?_
  conv => rhs; arg 2; rw [sum_comm]
  rw [←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [←sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

omit [NeZero L] [Fintype I] [Fintype J] in
theorem unshift (u : Bool → I → Site L → ℝ) (w : Bool → J → Site L → ℝ)
    {Z : Finset (Site L)} (hz : 0 < (Z.card:ℝ)) :
    source (couple u w) - smear Z (source (couple u w)) =
      fun b a k q => (∑ z ∈ Z, moved u w z b a k q)/Z.card := by
  funext b a k q
  simp only [Pi.sub_apply,smear_value,source,moved,sum_sub_distrib,sum_const,nsmul_eq_mul,sub_div]
  rw [mul_div_cancel_left₀ _ hz.ne']

theorem release (hu : ∀ o, Packet d r X P A (u o)) (hw : ∀ o, Packet d r Y Q A (w o))
    (hψ : State σ N ψ) (hm : Free M) (hE : 0 ≤ E) (hn : (N:ℝ) ≤ E^2*volume L)
    (ht : 0 < t) (ht' : t ≤ 1/100) (htr : t ≤ r) (hL : 1 ≤ t*L) :
    Side.Charged (bundle ψ M (source (couple u w) - smear (part L t) (source (couple u w))))
      ψ (shell L t) (4 * price L A d r t E) := by
  have ht₀ : t ≤ 1/20 := by linarith
  have hc := part_pos L ht ht₀
  rw [unshift _ _ hc]
  intro S R hS hR
  apply Relay.avg_bound hc (W:=moved u w)
  intro z hz
  have he := (mem_filter.mp ((part_bound ht ht₀).2 hz)).2
  rw [moved_eq]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g:=fun _ =>
    price L A d r t E*√(occ ψ S) + price L A d r t E*√(occ ψ S)) (fun o _ =>
    (abs_add_le ..).trans (add_le_add
      ((hu o).drift (hw o) hψ (block_free hm o) hE hn ht ht' htr hL he _ _ hS hR)
      ((hw o).drift (hu o) hψ (block_free hm o).flip hE hn ht ht' htr hL he _ _ hS hR)))).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat]
  ring

end Patchwork
end Moat
