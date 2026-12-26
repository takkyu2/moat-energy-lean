module

public import Moat.HazelSquare
public import Moat.TrayInverse
public import Moat.TrayDirect

/-! # Uniform difference bounds for the regularized dispersion quotient
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Hazel
open Moat.Chords Moat.Mirror Moat.Skein
variable {L : ℕ} [NeZero L] {I J E : Type} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {w s t a b c d B : ℝ} {k p P : Site L} {χ f μ : Site L → ℝ}
  {H : J → Site L → ℝ} {T : Skein.Input L J E}
local notation "𝑉" => volume L
local notation "𝒈" => (fun k : Site L => g (momentum k))

open Moat.Tray Moat.Atlas
variable {x y : Index L} {n : ℕ}
local notation "𝒔" => Tray.dispersion (L:=L) first
local notation "𝒕" => Tray.dispersion (L:=L) kp
local notation "𝒟" => (fun z : Index L => den w (𝒔 z) (𝒕 z))


omit [NeZero L] in
theorem band_square (k : Site L) : 𝒈 k^2 = height k^2 := by rw [height,sq_abs]

theorem close (ht : 32*n*step L ≤ w) (hy : Reach n x y) :
    𝒟 x/8 ≤ 𝒟 y ∧ 𝒟 y ≤ 4*𝒟 x := by
  have hl := step_pos L
  have he := pow_le_pow_left₀ (by positivity) ht 2
  obtain ⟨h₁,h₂⟩ := gain_sq (first_path L) hy
  obtain ⟨k₁,k₂⟩ := gain_sq (paths L).2.1 hy
  simp only [den,Tray.dispersion,band_square]
  constructor
  · linarith only [he,h₁,k₁,sq_nonneg w,sq_nonneg (height (first y)),sq_nonneg (height (kp y))]
  linarith only [he,h₂,k₂,sq_nonneg w,sq_nonneg (height (first x)),sq_nonneg (height (kp x))]

theorem smooth (hd : 0 < d) (hs : step L ≤ d) (hw : step L/d ≤ w)
    (ht : 32*n*step L ≤ w) (x : Index L) :
    At d (Sq (4*𝒟 x)) n 𝒔 x ∧ At d (Sq (4*𝒟 x)) n 𝒕 x ∧
    At d (Sq (allowance (Tray.constant n) n/(𝒟 x/8)^2)) n (fun y => (𝒟 y)⁻¹) x := by
  have hp := (div_pos (step_pos L) hd).trans_le hw
  have hx : w^2 ≤ 𝒟 x := by unfold den; linarith only [sq_nonneg (𝒔 x),sq_nonneg (𝒕 x)]
  have hx' := (sq_pos_of_pos hp).trans_le hx
  have hb := mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (div_pos (step_pos L) hd).le hw 2).trans hx) (by norm_num : (0:ℝ) ≤ 4)
  have h₁ : At d (Sq (4*𝒟 x)) n 𝒔 x := by
    apply Tray.band hd hs (first_path L) hb
    intro y hy
    apply le_trans _ (close ht hy).2
    rw [← band_square]
    change (𝒔 y)^2 ≤ 𝒟 y
    unfold den
    linarith only [sq_nonneg w,sq_nonneg (𝒕 y)]
  have h₂ : At d (Sq (4*𝒟 x)) n 𝒕 x := by
    apply Tray.band hd hs (paths L).2.1 hb
    intro y hy
    apply le_trans _ (close ht hy).2
    rw [← band_square]
    change (𝒕 y)^2 ≤ 𝒟 y
    unfold den
    linarith only [sq_nonneg w,sq_nonneg (𝒔 y)]
  refine ⟨h₁,h₂,At.inverse (by positivity : 0 < 𝒟 x/8)
    (by unfold Tray.constant; positivity) ?_ (fun y hy => (close ht hy).1)⟩
  have h₀ : At d (Sq ((𝒟 x)^2)) n (fun _ => w^2) x :=
    At.const (P:=Sq ((𝒟 x)^2)) (pow_le_pow_left₀ (sq_nonneg _) hx 2) (by simp [Sq];positivity) d n x
  have hh := h₀.plus ((h₁.times h₁).plus (h₂.times h₂))
  refine (hh.sq_up ?_).congr (fun _ _ => by unfold den;ring)
  unfold Tray.constant
  have hh' := mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=n) (by norm_num : (1:ℝ) ≤ 4))
    (sq_nonneg (𝒟 x))
  linarith only [hh',sq_nonneg (𝒟 x)]

end Hazel
end Moat
