module

public import Moat.VaneSplit

/-! # Averaging the reflected vector with the original angular normalization
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Vane

open Moat.Chords Moat.Shear Moat.Spectral Moat.Sill Moat.Plateau Moat.Aperture
variable {L : ℕ} [NeZero L] {Z Y W X : Finset (Site L)}
  {k l v q p i j : Site L} {α η A C B d t r a w u s ε b δ e ρ σ : ℝ} {n : ℕ}
  {o : Bool} {m f h g₀ μ : Site L → ℝ} {U : Bool → Site L → ℝ}
local notation "𝒴" => disk L r
local notation "𝒲" => disk L (r+16*s)
local notation "𝒳" => Cloud.part L u
local notation "𝑉" => volume L

theorem reached {J : Type} [Fintype J] {M : Site L → J → ℝ} {j : J}
    (ht : ∀ x ∈ X, gap x 0 ≤ t) (h : Tray.run X M n k j ≠ 0) :
    ∃ l, gap l k ≤ 4*n*t ∧ M l j ≠ 0 := by
  rw [Tray.expand] at h
  obtain ⟨v,_,hv⟩ := exists_ne_zero_of_sum_ne_zero h
  refine ⟨k+v,?_,right_ne_zero_of_mul hv⟩
  have he := gap_shift v 0 k
  rw [zero_add,add_comm v k] at he
  linarith only [he,Tray.width ht (left_ne_zero_of_mul hv)]

theorem run_sq {J : Type} [Fintype J] {M : Site L → J → ℝ}
    (hx : 0 < (X.card:ℝ)) (ht : ∀ x ∈ X, gap x 0 ≤ t)
    (h : ∀ l, gap l k ≤ 4*n*t → ∑ j, M l j^2 ≤ B) :
    ∑ j, Tray.run X M n k j^2 ≤ B := by
  have hp := Tray.nonnegative X n
  have hm := Tray.probability hx n
  simp only [Tray.expand]
  refine (sum_le_sum fun j _ => Ray.mean_sq hp hm (fun v => M (k+v) j)).trans ?_
  rw [sum_comm]
  have hh (v : Site L) : ∑ j, Tray.distribution X n v * M (k+v) j^2 ≤
      Tray.distribution X n v * B := by
    rw [←mul_sum]
    by_cases hv : Tray.distribution X n v = 0
    · simp [hv]
    have he := gap_shift v 0 k
    rw [zero_add,add_comm v k] at he
    exact mul_le_mul_of_nonneg_left (h (k+v) (by linarith only [he,Tray.width ht hv])) (hp _)
  simpa only [←sum_mul,hm,one_mul] using sum_le_sum (s:=univ) (fun v _ => hh v)

theorem reflected_sq (hz : Plateau.Window s r ε Z) (hα : 0 < α)
    (he : 0 ≤ ε) (hr : 2*(r+16*s) ≤ ε*α) (o : Bool) (k : Site L) :
    ∑ j, reflected α 𝒴 𝒲 o k j^2 ≤ (1+ε)^2 / toll α o k := by
  simpa only [reflected,one_pow,←mul_div_assoc,mul_one] using
    take_sq hz hα he hr (fun _ => 1) o k

theorem reflected_uniform (hz : Plateau.Window s r ε Z) (hα : 0 < α)
    (he : 0 ≤ ε) (hr : 2*(r+16*s) ≤ ε*α) (o : Bool) (k : Site L) :
    Tray.Ball (1/α) (reflected α 𝒴 𝒲 o k) := by
  refine (reflected_sq hz hα he hr o k).trans ?_
  rw [div_le_div_iff₀ (toll_pos hα o k) hα,one_mul,Sill.toll]
  have hi := pow_le_pow_left₀ (by positivity : 0 ≤ 1+ε)
    (by linarith only [hz.small] : 1+ε ≤ 2) 2
  exact mul_le_mul (by linarith only [hi,pi_gt_three]) (le_max_left ..) hα.le (by positivity)

end Vane
end Moat
