module

public import Moat.LinenRow

/-! # A contraction on the pair label and its exact dual expansion
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Linen
open Moat.Chords Moat.Spectral Moat.Pane Moat.Axial
variable {L : ℕ} [NeZero L] {x y z k m l v i q t : Site L} {r a d : ℝ}
    {Z W : Finset (Site L)}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
local notation "𝑲" => Site L
local notation "𝑱" => Axial.Label L
set_option maxHeartbeats 900000

def slice (U : 𝑱 → E) (z t : 𝑲) := fourier (fun i => U (i,i+t)) z

def pack (Z : Finset 𝑲) (U : 𝑱 → E) (z : 𝑲) :=
  (size Z z:ℂ)⁻¹ • ∑ t, row Z t z • slice U z t

theorem pack_le (Z : Finset 𝑲) (U : 𝑱 → E) (z : 𝑲) :
    ‖pack Z U z‖^2 ≤ ∑ t, ‖slice U z t‖^2 := by
  have hs := size_nonneg Z z
  rcases hs.eq_or_lt with h|h
  · simp only [pack,←h,Complex.ofReal_zero,inv_zero,zero_smul,norm_zero,
      zero_pow (by decide : 2 ≠ 0)]
    exact sum_nonneg fun _ _ => sq_nonneg _
  rw [pack,norm_smul,mul_pow,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h,
    inv_pow,inv_mul_le_iff₀ (by positivity),size_sq]
  exact Skein.dot _ _

theorem contract (Z : Finset 𝑲) (U : 𝑱 → E) :
    ∑ z, ‖pack Z U z‖^2 ≤ ∑ j, ‖U j‖^2 := by
  refine (sum_le_sum (s:=univ) fun z _ => pack_le Z U z).trans ?_
  rw [sum_comm,diagonal]
  simp only [slice,parseval,le_refl]

theorem unpack (Z : Finset 𝑲) (U : 𝑱 → E) (z : 𝑲) :
    (size Z z:ℂ) • pack Z U z = ∑ t, row Z t z • slice U z t := by
  by_cases h : size Z z = 0
  · have hz : ∑ t, ‖row Z t z‖^2 = 0 := by rw [←size_sq,h];norm_num
    have hh (t : 𝑲) : row Z t z = 0 := by
      simpa using (sum_eq_zero_iff_of_nonneg
        (fun _ _ => sq_nonneg _)).mp hz t (mem_univ _)
    simp [h,hh]
  rw [pack,smul_smul,mul_inv_cancel₀ (by exact_mod_cast h),one_smul]

theorem channel (Z : Finset 𝑲) (t i x : 𝑲) :
    (∑ z, phase z x * row Z t z * conj (plane z i)) = (Axial.pair Z (i,i+t) x:ℂ) := by
  rw [base_move,←synthesis (base Z t) (x-i)]
  refine sum_congr rfl fun z _ => ?_
  simp only [plane,sub_eq_add_neg,phase_add,phase_neg,map_div₀,map_natCast,row,smul_eq_mul]
  ring

theorem expand (Z : Finset 𝑲) (U : 𝑱 → E) (x : 𝑲) :
    ∑ j, (Axial.pair Z j x:ℂ) • U j =
      ∑ z, phase z x • (size Z z:ℂ) • pack Z U z := by
  simp only [unpack,smul_sum]
  rw [diagonal,sum_comm (f:=fun z t => phase z x • row Z t z • slice U z t)]
  refine sum_congr rfl fun t _ => ?_
  simp only [slice,fourier,smul_sum,smul_smul]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [←mul_assoc,←Finset.sum_smul,channel]

end Linen
end Moat
