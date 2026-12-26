module

public import Moat.GlideFixed

/-! # Telescoping translates without a logarithmic commutator loss
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Glide
open Moat.SpanPair
open Moat.Chords Moat.Cloud Moat.Across Moat.Aperture Moat.Spectral
variable {L : ℕ} [NeZero L] {k l q v z : Site L}
    {Z Y : Finset (Site L)} {r d t A B : ℝ} {f g : Site L → ℝ}


open Moat.Track
variable {H : ℕ} {u : ℝ} {P i : Site L} {x y : Ix H}

open Moat.Opposite
variable {k' l' : Site L} {τ w a b : ℝ}


open Moat.Pane
variable {Q : Site L}

open Moat.Dual Moat.Localized
variable {S R X : Finset (Site L)} {N j : ℕ} {ψ : Wave (Site L)}
  {M : Family L Unit (Site L)} {rep : Repulsion}
  {W : Site L → Site L → Site L → ℝ} {U : Site L → Site L → ℝ}

variable {h w : ℝ} {m : ℕ}


def target (Z : Finset (Site L)) (f g : Site L → ℝ) (r τ a : ℝ) :=
  smear (tiles L τ a) (Lens.raw (liftAt Z f g r τ))

def sumCost (L N : ℕ) (τ a : ℝ) := a*√(volume L/τ)+√N

def moveCost (L N : ℕ) (r τ t a : ℝ) :=
  10^106*t*sumCost L N τ a/(r*τ)

theorem fare_bound (hψ : State rep N ψ) (p : Sector r τ Z f g)
    (ht : 0 < t) (ha : 0 < a) (hb : 0 < b) (hba : b ≤ 4*a) (hbd : b ≤ d) :
    10^70*(10^34*(b/(r*τ)))*fare ψ S R τ t a ≤ moveCost L N r τ t d*√(occ ψ S) := by
  have hr := p.window.1
  have hτ := p.pos
  have hv := volume_pos L
  have hh : b/a*√(occ ψ R) ≤ 4*√N :=
    mul_le_mul ((div_le_iff₀ ha).mpr hba) (sqrt_le_sqrt (occ_le hψ R)) (sqrt_nonneg _) (by norm_num)
  have he : b*√(volume L/τ) ≤ d*√(volume L/τ) :=
    mul_le_mul_of_nonneg_right hbd (sqrt_nonneg _)
  rw [fare,mul_left_comm, mul_comm (moveCost ..)]
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  rw [show 10^70*(10^34*(b/(r*τ)))*(t*√(volume L/τ)+t/a*√(occ ψ R)) =
    10^104*t*(b*√(volume L/τ)+b/a*√(occ ψ R))/(r*τ) by ring,moveCost,sumCost]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hd := hb.trans_le hbd
  linarith only [mul_le_mul_of_nonneg_left hh ht.le,mul_le_mul_of_nonneg_left he ht.le,
    show 0 ≤ t*d*√(volume L/τ) by positivity,show 0 ≤ t*√N by positivity]

theorem shift (p : Sector r τ Z f g) (hψ : State rep N ψ) (hm : Free M)
    (ht : 0 < t) (hl : 1 ≤ t*L) (ha : 0 < a) (hb : 0 < b)
    (hab : a ≤ b) (hba : b ≤ 4*a) (hbt : b ≤ t) (hτ : 10^4*b ≤ τ^2) :
    Side.Charged (bundle ψ M (target Z f g r τ b - target Z f g r τ a))
      ψ (shell L t) (2*moveCost L N r τ t b) := by
  have hx := tiles_blur (L:=L) p.pos p.top ha (by linarith)
  have hy := tiles_blur (L:=L) p.pos p.top hb (by linarith)
  intro S R hs hr
  rw [target,target,smear_difference,rect_bundle_sub,two_mul,add_mul]
  exact (abs_sub ..).trans (add_le_add
    ((changing p hy hbt hτ hl hx (hab.trans hbt) (by linarith) hs hr hm hψ.unit).trans
      (fare_bound hψ p ht hb ha (by linarith) hab))
    ((changing p hx (hab.trans hbt) (by linarith) hl hy hbt hτ hs hr hm hψ.unit).trans
      (fare_bound hψ p ht ha hb hba le_rfl)))

def running (L N j : ℕ) (r τ t a : ℝ) :=
  4*10^106*t*(a*√(volume L/τ)+(j:ℝ)*√N)/(r*τ)

theorem moves (p : Sector r τ Z f g) (hψ : State rep N ψ) (hm : Free M)
    (ht : 0 < t) (hl : 1 ≤ t*L) (hh : 0 < h) (hha : h ≤ a)
    (hat : a ≤ t) (hτ : 10^4*a ≤ τ^2) (j : ℕ) (hj : a ≤ 4^j*h) :
    Side.Charged (bundle ψ M (target Z f g r τ a - target Z f g r τ h))
      ψ (shell L t) (running L N j r τ t a) := by
  have h₀ := p.window.1
  have h₁ := p.pos
  have ha := hh.trans_le hha
  induction j generalizing a with
  | zero =>
    have he : a = h := le_antisymm (by simpa using hj) hha
    intro S R _ _
    rw [he,rect_bundle_sub,sub_self,abs_zero,running]
    positivity
  | succ j ih =>
    have hc : 0 ≤ t*a*√(volume L/τ) := by positivity
    have hc' : 0 ≤ t*√N := by positivity
    by_cases he : a ≤ 4*h
    · refine (shift p hψ hm ht hl hh ha hha he hat hτ).increase ?_
      rw [moveCost,running,sumCost,Nat.cast_add,Nat.cast_one,←mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith only [hc,hc',show 0 ≤ t*j*√N by positivity]) (by positivity)
    rw [pow_succ',mul_assoc] at hj
    have hv := shift p hψ hm ht hl (by positivity : 0 < a/4) ha (by linarith)
      (by linarith) hat hτ
    refine (hv.gap (ih (by linarith) (by linarith) (by linarith) (by linarith) (by positivity))).increase ?_
    rw [moveCost,running,running,sumCost,Nat.cast_add,Nat.cast_one,
      ←mul_div_assoc,←add_div]
    exact div_le_div_of_nonneg_right (by linarith only [hc,hc']) (by positivity)

end Glide
end Moat
