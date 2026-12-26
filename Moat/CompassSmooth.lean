module

public import Moat.CompassCoarse
public import Moat.LensCharges
public import Moat.Trio

/-! # The square estimate and geometric support survive repeated momentum averages
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Compass

open Moat.Chords Moat.Atlas Moat.Shear Moat.Slant
variable {L : ℕ} [NeZero L] {k l q z P : Site L} {o : Bool}
  {u v a b c₀ t x y R α η σ r D e : ℝ}

open Moat.Patchwork
variable {J : Type} [Fintype J] {A C d w : ℝ} {W : Site L → J → ℝ}
    {F : Site L → Site L → J → ℝ} {Z : Finset (Site L)}

theorem smooth_le (hz : 0 < (Z.card:ℝ)) (h : ∀ z ∈ Z, (∑ j, W (P+z) j^2) ≤ A) :
    ∑ j, Trio.smooth Z W P j ^ 2 ≤ A := by
  simp only [Trio.smooth,Lens.blur,Trio.row,div_pow,←sum_div]
  rw [div_le_iff₀ (by positivity)]
  refine (sum_le_sum fun j _ => Lens.linear_CS Z (fun z => W (P+z) j)).trans ?_
  rw [←mul_sum,sum_comm]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum h) hz.le).trans_eq ?_
  rw [sum_const,nsmul_eq_mul]
  ring

omit [Fintype J] in
theorem smooth_at {j : J} (h : Trio.smooth Z W P j ≠ 0) : ∃ z ∈ Z, W (P+z) j ≠ 0 := by
  by_contra! he
  exact h (by simp [Trio.smooth,Lens.blur,Trio.row,sum_eq_zero he])

theorem Sheets.smooth (h : Sheets α η t A W) (hz : 0 < (Z.card:ℝ))
    (hd : ∀ z ∈ Z, gap z 0 ≤ w) :
    Sheets α η (t+2*w) A (Trio.smooth Z W) := by
  intro p hp
  obtain ⟨z,hz',he⟩ := exists_max_image Z (fun z => ∑ j, W (p+z) j ^ 2)
    (card_pos.mp (by exact_mod_cast hz))
  have hh : W (p+z) ≠ 0 := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hp
    obtain ⟨y,hy,hy'⟩ := smooth_at hj
    have h₁ := (sq_pos_of_ne_zero hy').trans_le
      (single_le_sum (f:=fun j => W (p+y) j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j))
    have h₂ := h₁.trans_le (he y hy)
    intro hm
    simp [hm] at h₂
  obtain ⟨o,k,l,hp',hl⟩ := h _ hh
  exact ⟨o,k,l,hp'.shift (hd _ hz'),(smooth_le hz he).trans hl⟩

theorem Sheets.cost (h : Sheets α η t A W) (s : Grid L α η t R σ)
    (hA : 0 ≤ A) (he : 0 ≤ e) (hη : η ≤ e*α) (P : Site L) :
    ∑ j, W P j^2 ≤ ((1+e)*A)*π*jacobian α η σ P := by
  by_cases hp : W P = 0
  · simp only [hp,Pi.zero_apply,zero_pow (by decide : 2 ≠ 0),sum_const_zero]
    exact mul_nonneg (by positivity) (jacobian_nonneg ..)
  obtain ⟨o,k,l,hp',hl⟩ := h _ hp
  exact hl.trans ((mul_le_mul_of_nonneg_left (hp'.relative s he hη)
    (show 0 ≤ A*π by positivity)).trans_eq (by ring))

end Compass
end Moat
