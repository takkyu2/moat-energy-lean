module

public import Moat.CompassSight
public import Moat.ReceiverFold

/-! # Reading the angular position through the vector-valued extension
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Compass

open Moat.Chords Moat.Atlas Moat.Shear Moat.Slant
variable {L : ℕ} [NeZero L] {k l q z P v : Site L} {o : Bool}
  {u a b c₀ t x y R α η σ r D e : ℝ}

open Moat.Patchwork
variable {J : Type} [Fintype J] {A C d w : ℝ} {W : Site L → J → ℝ}
    {F : Site L → Site L → J → ℝ} {Z : Finset (Site L)}

variable {H : Type} [Fintype H] {Q : J → H → Site L → ℝ}
  {M : Site L → J × H → ℝ}

open Moat.Receiver
variable {U : Bool → J → Site L → ℝ} {V Y : Bool → H → Site L → ℝ}
    {D₀ : ℝ}

theorem folded {K : Type} [Fintype K] {M : Site L → Bool × J × K → ℝ}
    (h : Sheets α η t A M) : Sheets α η t A (fold M) := by
  intro p hp
  have hm : M p ≠ 0 := fun he => hp (funext fun _ => congrFun he _)
  obtain ⟨o,k,l,hx,hs⟩ := h p hm
  exact ⟨o,k,l,hx,by simpa only [Receiver.fold,Fintype.sum_prod_type] using hs⟩

theorem read_pair (h : Ends (2*α) (η/4) A U V)
    (hx : radius k l + gap P (k+l) ≤ t)
    (hj : ∀ o i l v, V o i l ≠ 0 → Y o i v ≠ 0 → jac o v ≤ jac o l+b)
    {i : J} {j : H} (hi : U o i k ≠ 0) (hl : V o j l ≠ 0) (hv : Y o j v ≠ 0) :
    Pair α η t o P k l ∧ jac o v ≤ jac o l+b := by
  obtain ⟨_,ha,hc⟩ := h.tip _ _ _ hi
  have hp := gap_nonneg P (k+l)
  unfold radius at hx
  exact ⟨⟨by linarith only [hx,hp,height_nonneg l],
    by linarith only [hx,hp,height_nonneg k],
    by linarith only [hx,height_nonneg k,height_nonneg l],ha,hc,h.arc _ _ _ hl o⟩,
    hj _ _ _ _ hl hv⟩

theorem read_lift (h : Ends (2*α) (η/4) A U V)
    (hd : Data (2*α) (η/4) A C t (couple U V))
    (hj : ∀ o i l v, V o i l ≠ 0 → Y o i v ≠ 0 → jac o v ≤ jac o l+b) :
    Reads α η t b (fold (lift (2*α) C (couple U V))) (byAxis J Y) := by
  rintro p v ⟨o,i⟩ j hm hv
  let s := (o,i,j)
  change Y o j v ≠ 0 at hv
  change lift (2*α) C (couple U V) p s ≠ 0 at hm
  obtain ⟨_,hx⟩ := hd.witness (p:=p) (fun he => hm (congrFun he s))
  let k := (best p).1
  let l := (best p).2
  change radius k l + gap p (k+l) ≤ t at hx
  have hp := lt_of_le_of_ne (hd.support p s).1 (Ne.symm hm)
  have he := (hp.trans_le (hd.support p s).2).ne'
  change U o i k * V o j l + U o i l * V o j k ≠ 0 at he
  by_cases hh : U o i k * V o j l = 0
  · rw [hh,zero_add] at he
    have hy : radius l k + gap p (l+k) ≤ t := by
      rw [radius,add_comm (height l),add_comm l k]
      exact hx
    exact ⟨o,l,k,read_pair h hy hj (left_ne_zero_of_mul he) (right_ne_zero_of_mul he) hv⟩
  exact ⟨o,k,l,read_pair h hx hj (left_ne_zero_of_mul hh) (right_ne_zero_of_mul hh) hv⟩

end Compass
end Moat
