module

public import Moat.PatchCharge

/-! # Telescoping the multiplier at two independent scales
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
variable {F : Site L → Site L → J → ℝ} {i : J}
open Moat.Track
variable {H : ℕ} {Z S R : Finset (Site L)}
open Moat.Spectral Moat.Dual Moat.Localized
variable {Y : Finset (Site L)} {U : Site L → J → ℝ}
    {W : Site L → Site L → J → ℝ} {a b D : ℝ}
variable {N : ℕ} {σ : Repulsion} {ψ : Wave (Site L)}
    {M : Family L Unit J} {h E G : ℝ}
open Moat.Cloud
variable {X Y' : VectorMask L Unit J}

theorem fare_pos (ht : 0 ≤ t) (hE : 0 ≤ E) (a : ℝ) : 0 ≤ fare t a E :=
  add_nonneg ht (mul_nonneg (sqrt_nonneg _) hE)

theorem compare (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hE : 0 ≤ E)
    (hba : b ≤ 4*a) : fare t a E ≤ 2*fare t b E := by
  have he : √(t/a) ≤ 2*√(t/b) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt (by positivity),mul_pow,sq_sqrt (by positivity)]
    field_simp
    linarith only [hba]
  rw [fare,fare]
  linarith only [ht,mul_le_mul_of_nonneg_right he hE]

theorem halve (ha : 0 < a) (ht : 0 < t) (hE : 0 ≤ E) :
    a/4 * fare t (a/4) E ≤ a * fare t a E/2 := by
  have he := compare (by positivity : 0 < a/4) ha ht hE (by linarith)
  linarith only [mul_le_mul_of_nonneg_left he ha.le]

variable (hw : Data α η A C d F) (hs : ∀ k l, Sparse B (F k l))
    (hp : 0 ≤ D) (hD : weight α C B ≤ D^2)
    (hψ : State σ N ψ) (hm : Free M) (hE : 0 ≤ E) (hn : bound N ψ h E)
    (hh : 0 < h) (hl : 1 ≤ h*L)
include hw hs hp hD hψ hm hE hn hh hl


theorem shift (ha : h ≤ a) (hab : a ≤ b) (hba : b ≤ 4*a)
    (hb' : b ≤ 1/20) (hbt : b ≤ t) :
    Side.Charged (bundle ψ M (target α C b F - target α C a F))
      ψ (shell L t) (8*(gain α*D)*(b*fare t b E)*√(volume L)) := by
  have ha₀ := hh.trans_le ha
  have hb := ha₀.trans_le hab
  have ht := hb.trans_le hbt
  have hx := changing hw hs hp hD hψ hm hE hn hh hl ha (hab.trans hb') (hab.trans hbt) hb hb' hbt
  have hy := changing hw hs hp hD hψ hm hE hn hh hl (ha.trans hab) hb' hbt ha₀ (hab.trans hb') (hab.trans hbt)
  rw [target,target,smear_difference]
  refine (hy.subtract hx).increase ?_
  have hf := fare_pos ht.le hE b
  have hg := gain_pos α
  have hz := compare ha₀ hb ht hE hba
  have hm₁ := mul_le_mul_of_nonneg_right hab hf
  have hm₂ := mul_le_mul_of_nonneg_left hz hb.le
  rw [←add_mul]
  apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left hm₁ (mul_nonneg hg.le hp),
    mul_le_mul_of_nonneg_left hm₂ (mul_nonneg hg.le hp),
    show 0 ≤ gain α * D * b * fare t b E by positivity]

theorem moves (ha : h ≤ a) (ha' : a ≤ 1/20) (hat : a ≤ t) :
    Side.Charged (bundle ψ M (target α C a F - target α C h F))
      ψ (shell L t) (16*(gain α*D)*(a*fare t a E)*√(volume L)) := by
  have ha₀ := hh.trans_le ha
  have ht := ha₀.trans_le hat
  have hg := gain_pos α
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (a/h) (by norm_num : (1:ℝ) < 4)
  rw [div_lt_iff₀ hh] at hj
  induction j generalizing a with
  | zero =>
    rw [pow_zero,one_mul] at hj
    exact False.elim (not_lt_of_ge ha hj)
  | succ j ih =>
    by_cases he : a ≤ 4*h
    · have hf := fare_pos ht.le hE a
      refine (shift hw hs hp hD hψ hm hE hn hh hl le_rfl ha he ha' hat).increase ?_
      gcongr
      norm_num
    rw [pow_succ',mul_assoc] at hj
    have hx := shift hw hs hp hD hψ hm hE hn hh hl (by linarith : h ≤ a/4)
      (by linarith) (by linarith) ha' hat
    have hy := ih (by linarith : h ≤ a/4) (by linarith) (by linarith) (by positivity) (by linarith)
    refine (hx.gap hy).increase ?_
    rw [←add_mul]
    apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left (halve ha₀ ht hE) (mul_nonneg hg.le hp)]

end Patchwork
end Moat
