module

public import Moat.TariffMove
public import Moat.FarSplitMark

/-! # Signed diagonal arcs on all tori, with a lower lattice count
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Coral
open Moat.Chords Moat.Shear Moat.Atlas
variable {L : ℕ} [NeZero L] {i j : ZMod L} {k p P q : Site L}
    {w t r η θ α B a b x y u v d δ : ℝ}
local notation "𝑉" => volume L
local notation "𝒔" => Chords.s (L:=L)
local notation "𝒄" => Chords.c (L:=L)
local notation "𝒈" => Tariff.band (L:=L)


theorem neg_cos (i : ZMod L) : 𝒄 (-i) = 𝒄 i := by
  have hh := trig_sum i (-i)
  rw [add_neg_cancel,show 𝒄 0 = 1 by simp [Chords.c,angle],
    show 𝒔 0 = 0 by simp [Chords.s,angle]] at hh
  linear_combination -𝒄 (-i)*cs i - 𝒄 i*hh.1 - 𝒔 i*hh.2

def orient (p i : ZMod L) := if 0 ≤ 𝒔 p then -i else i

omit [NeZero L] in
theorem orient_inj (p : ZMod L) : Function.Injective (orient p) := by
  by_cases hp : 0 ≤ 𝒔 p <;> intro i j h <;> simpa [orient,hp] using h

theorem oriented (p i : ZMod L) (h : 0 ≤ 𝒔 i) :
    𝒄 (orient p i) = 𝒄 i ∧ 𝒔 p * 𝒔 (orient p i) ≤ 0 := by
  rw [orient]
  split
  next hp =>
    rw [neg_cos,FarSplit.sine_neg]
    exact ⟨rfl,mul_nonpos_of_nonneg_of_nonpos hp (neg_nonpos.mpr h)⟩
  next hp => exact ⟨rfl,mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hp) h⟩

def window (p : ZMod L) (a r : ℝ) :=
  univ.filter fun i : ZMod L => |𝒄 i - a| ≤ r ∧ 𝒔 p*𝒔 i ≤ 0

theorem node_count (hr : 0 < r) (hr' : r ≤ 1) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hl : Atlas.step L ≤ r) (p : ZMod L) :
    r*L/10 ≤ ((window p a r).card:ℝ) := by
  let z := arccos a
  let d := Atlas.step L
  let t := ⌊z/d⌋₊
  let m := ⌊r/d⌋₊
  have hz : 0 ≤ z := arccos_nonneg _
  have hz' : z ≤ π/2 := arccos_le_pi_div_two.mpr ha
  have hd : 0 < d := step_pos _
  have hw : d*L = 2*π := width _
  have ht : (t:ℝ)*d ≤ z := (le_div_iff₀ hd).mp (Nat.floor_le (by positivity))
  have ht' : z < ((t:ℝ)+1)*d := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
  have hm : (m:ℝ)*d ≤ r := (le_div_iff₀ hd).mp (Nat.floor_le (by positivity))
  have hm' : r < ((m:ℝ)+1)*d := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
  have hi (j : ℕ) (hj : j < m+1) :
      t+j < L ∧ |angle ((t+j:ℕ):ZMod L) - z| ≤ r ∧ angle ((t+j:ℕ):ZMod L) ≤ π := by
    have hj₁ : (j:ℝ)*d ≤ (m:ℝ)*d := mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.le_of_lt_succ hj) hd.le
    have hj₂ : 0 ≤ (j:ℝ)*d := by positivity
    have hp : ((t:ℝ)+j)*d ≤ π := by linarith only [ht,hj₁,hm,hz',hr',pi_gt_three]
    have hu : t+j < L := by
      have hu := lt_of_mul_lt_mul_right (by linarith only [hw,hp,pi_pos] :
        ((t:ℝ)+j)*d < (L:ℝ)*d) hd.le
      exact_mod_cast hu
    rw [angle,ZMod.val_natCast,Nat.mod_eq_of_lt hu,Nat.cast_add,
      show 2*π*(((t:ℝ)+j)/L) = ((t:ℝ)+j)*d by dsimp [d,Atlas.step];ring]
    exact ⟨hu,abs_le.mpr ⟨by change d ≤ r at hl;linarith only [hl,ht',hj₂],
      by linarith only [ht,hj₁,hm]⟩,hp⟩
  let f (j : ℕ) := orient p ((t+j:ℕ):ZMod L)
  have hf : Set.InjOn f (↑(range (m+1)) : Set ℕ) := by
    intro i hi' j hj he
    have hv := congrArg ZMod.val (orient_inj p he)
    rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (hi i (mem_range.mp hi')).1,
      Nat.mod_eq_of_lt (hi j (mem_range.mp hj)).1] at hv
    omega
  have hs : (range (m+1)).image f ⊆ window p a r := by
    intro i hi'
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi'
    have hv := (hi j (mem_range.mp hj)).2
    have hu : 0 ≤ 𝒔 ((t+j:ℕ):ZMod L) :=
      sin_nonneg_of_nonneg_of_le_pi (by unfold angle;positivity) hv.2
    obtain ⟨h₁,h₂⟩ := oriented p _ hu
    refine mem_filter.mpr ⟨mem_univ _,?_,h₂⟩
    rw [show f j = _ from rfl,h₁]
    have he := (abs_cos_sub_cos_le _ _).trans hv.1
    rwa [show cos z = a from cos_arccos (by linarith) ha'] at he
  have hh := card_le_card hs
  rw [card_image_of_injOn hf,card_range] at hh
  refine le_trans ?_ (Nat.cast_le.mpr hh)
  rw [Nat.cast_add,Nat.cast_one,div_le_iff₀ (by norm_num)]
  have hL : (0:ℝ) < L := by exact_mod_cast NeZero.pos L
  have he := mul_lt_mul_of_pos_right hm' hL
  rw [mul_assoc,hw] at he
  exact he.le.trans (mul_le_mul_of_nonneg_left (by linarith only [pi_lt_four]) (by positivity))

end Coral
end Moat
