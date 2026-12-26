module

public import Moat.MeadowPair

/-! # The full remote measurement and its radial move
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Meadow
open Moat.Chords Moat.Cloud Moat.Pane Moat.Across Moat.Spectral
open Moat.Dual Moat.Aperture Moat.Record Moat.Side
variable {L N j n : ℕ} [NeZero L] {k q i l : Site L}
    {Z Y W : Finset (Site L)} {r d t h τ δ a b w u v A B C θ α s ξ : ℝ}
    {f g m : Site L → ℝ} {F : Site L → Site L → ℝ}
    {ψ : Wave (Site L)} {T U : Tag L} {o : Bool}
local notation "𝑉" => volume L
local notation "𝑋" => innerCut L d h
local notation "𝑌" => Axial.cap (L:=L) d h true
local notation "𝑬" => edges L (16*δ^2) h


def square (ψ : Wave (Site L)) (T : Tag L) (f : Site L → ℝ) (r : ℝ) :=
  P ψ T (cut (shell L r) f) (cut (shell L r) f)

theorem diagonal (hc : Bridge.Centered ψ T s) (hs : 18*s ≤ 1/4) (hr : r ≤ 1/4)
    (hα : 0 < α) (hα' : α ≤ 1/16) :
    square ψ T (EdgeMask.remote α) r + P ψ T (Record.radial L r) (Record.radial L r) =
      ∑ o, Thicket.diagonal ψ T o (α/8) r := by
  simp only [Fintype.sum_bool,Thicket.diagonal,cut_edge,square,Record.radial,P,bill,
    ←sum_add_distrib]
  refine sum_congr rfl fun k _ => sum_congr rfl fun q _ => ?_
  by_cases ha : Spectral.atom ψ T k q = 0
  · simp [ha]
  by_cases hk : k ∈ shell L r
  · by_cases hq : q ∈ shell L r
    · simp only [rank,cut,hk,hq,↓reduceIte,one_mul,←add_mul]
      rw [←inclusion hα hα' hr hs hk hq (hc k q ha),add_mul,one_mul]
    simp [rank,cut,hq]
  simp [rank,cut,hk]

theorem variation (hψ : State .hard N ψ) (hs : Solo T) (hf : UnitMask f)
    (ht : 0 < t) (hl : 1 ≤ t*L) (hn : (N:ℝ) ≤ t*𝑉) (hr : t ≤ r) :
    |square ψ T f r - square ψ T f t| ≤ 36*cost ψ t := by
  let one : Unit → Site L → ℝ := fun _ => f
  have hu (k : Site L) : |f k| ≤ 1 := (abs_of_nonneg (hf k).1).trans_le (hf k).2
  have ho : Overlap one 1 := ⟨fun _ k => hu k,fun k => by rw [Fintype.sum_unique];exact hu k⟩
  let K := fun k q => rank f f k q * Spectral.atom ψ T k q
  have hp : Priced K ψ N univ 1 := by
    have he : model ψ (fun x (_ _ : Unit) => T x) one one = K := by
      funext k q
      simp only [model,Fintype.sum_unique]
      rfl
    rw [←he]
    exact model_price hψ hs ho ho (by norm_num) univ
  have hk : Spectral.Symmetric K := by
    intro k q
    simp only [K,rank,atom_comm ψ T k q,mul_comm (f k) (f q)]
  have he := hp.telescope hk zero_le_one ht hl hn hr (subset_univ _)
  unfold K at he
  rw [level,level,rect_bill,rect_bill,mul_one] at he
  exact he

end Meadow
end Moat
