module

public import Moat.SliceFace
public import Moat.PairLogTail

/-! # Two inverse square sums for strips of codimension one or two
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Slice
open FourLeg
variable {L : ℕ} [NeZero L] {Q P k l p q x y z u : Site L}
    {t a b c d ε C H r w h : ℝ} {T U : Duet.Kernel L} {f g : Site L → ℝ}
    {A B F G W : Array4 L ℝ} {s : Finset (Site L)}
local notation "𝑽" => Moat.volume L
local notation "𝑺" => Duet.tip L
set_option exponentiation.threshold 5000
open PairLog
variable {X : Type} [Fintype X] {v : X → ℝ}

theorem linear (hh : 0 < h) (hC : 0 ≤ C) (hs : ∀ k, h ≤ v k ∧ v k ≤ 1)
    (hd : ∀ t, h/2 ≤ t → ((disk v t).card:ℝ) ≤ C*t) :
    (∑ k, 1/v k^2) ≤ 8*C/h := by
  have he : disk v 1 \ disk v (h/2) = univ := by
    ext k
    have hx := hs k
    refine iff_of_true (Finset.mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,hx.2⟩,?_⟩)
      (mem_univ _)
    intro ht
    have hu : v k ≤ h/2 := (mem_filter.mp ht).2
    linarith only [hx.1,hh,hu]
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (1/(h/2)) (by norm_num : (1:ℝ)<2)
  have hx := decay_steps (f:=fun _ : X => 1) (h:=v) (fun _ => zero_le_one)
    (half_pos hh) hC (fun t ht => by simpa using hd t ht)
    ((div_lt_iff₀ (half_pos hh)).mp hj).le
  rw [he] at hx
  exact hx.trans_eq (by ring)

theorem quadratic (hh : 0 < h) (hu : h ≤ 1) (hC : 0 ≤ C) (hs : ∀ k, h ≤ v k ∧ v k ≤ 1)
    (hd : ∀ t, h ≤ t → ((disk v t).card:ℝ) ≤ C*t^2) :
    (∑ k, 1/v k^2) ≤ C*(9+8*log (1/h)) := by
  have he : disk v 1 = univ := by
    ext k
    exact iff_of_true (mem_filter.mpr ⟨mem_univ _,(hs k).2⟩) (mem_univ _)
  have hx := initial (f:=fun _ : X => 1) (h:=v) (fun _ => zero_le_one)
    hh hC (fun k => (hs k).1) (fun t ht => by simpa using hd t ht) hu
  rw [he] at hx
  exact hx.trans_eq (by ring)

end Slice
end Moat
