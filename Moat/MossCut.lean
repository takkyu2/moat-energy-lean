module

public import Moat.MossStep

/-! # An explicit logarithmic cutoff for the quartic term
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Moss
open Moat.Graft Moat.Bath
variable {X : Type} [Fintype X] {V : Pair X} {T : Triple X}
    {B R : ℕ} [NeZero B] {x y : Site B} {t n a b d g h v : ℝ}


open Moat.Sprig Moat.Chords Moat.Aperture
variable {p q : Site B} {r s : ℝ} {i j N : ℕ}

def cost (N : ℕ) := 144*(scale N)^2
def priceStep (N : ℕ) := 400000/(N:ℝ)

def profile (N : ℕ) (d : ℝ) := (∑ j ∈ Finset.range N, ramp j d)/(N:ℝ)
def cut (B : ℕ) [NeZero B] (N : ℕ) : Pair (Site B) :=
  fun x p => (profile N (reach x p) : ℂ)

theorem bounded (hN : 0 < N) (d : ℝ) : 0 ≤ profile N d ∧ profile N d ≤ 1 := by
  have hn : 0 < (N:ℝ) := by positivity
  rw [profile,div_le_iff₀ hn]
  refine ⟨div_nonneg (sum_nonneg fun _ _ => (unit _ _).1) hn.le,?_⟩
  simpa using sum_le_sum (s:=Finset.range N) fun j _ => (unit j d).2

theorem start (hN : 0 < N) (x : Site B) : cut B N x x = 1 := by
  have hn : 0 < (N:ℝ) := by positivity
  simp only [cut,profile,reach,gap_zero,zero_mul,show ∀ j, ramp j 0 = 1 from
    fun j => flat (pos j).le,sum_const,card_range,nsmul_eq_mul,mul_one,div_self hn.ne',
    Complex.ofReal_one]

theorem sym (B : ℕ) [NeZero B] (N : ℕ) : Sym (cut B N) := by
  intro i j
  simp only [cut,reach,gap_comm i j]

theorem size (hN : 0 < N) (x : Site B) : weight (cut B N x) ≤ cost N := by
  have he : weight (cut B N x) = ∑ p ∈ ball x (scale N), ‖cut B N x p‖^2 := by
    symm
    refine sum_subset (subset_univ _) fun p _ hp => ?_
    have h₀ : scale N < reach x p := lt_of_not_ge
      fun h => hp (mem_filter.mpr ⟨mem_univ _,h⟩)
    have h₁ : ∑ j ∈ Finset.range N, ramp j (reach x p) = 0 := by
      refine sum_eq_zero fun j hj => empty ?_
      linarith only [h₀,separated (mem_range.mp hj),pos j]
    simp [cut,profile,h₁]
  rw [he]
  have h₁ (p : Site B) : ‖cut B N x p‖^2 ≤ 1 := by
    rw [cut,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (bounded hN _).1]
    exact pow_le_one₀ (bounded hN _).1 (bounded hN _).2
  exact (sum_le_sum fun p _ => h₁ p).trans (by
    simpa [cost] using count x (show 1 ≤ scale N by linarith only [lower N]))

theorem gradient (hN : 0 < N) (x y : Site B) (h : adjacent x y) :
    weight (cut B N y - cut B N x) ≤ priceStep N := by
  have hn : 0 < (N:ℝ) := by positivity
  have he (p : Site B) : ‖(cut B N y - cut B N x) p‖^2 =
      (∑ j ∈ Finset.range N, (delta x y p j)^2)/(N:ℝ)^2 := by
    rw [Pi.sub_apply,cut,cut,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      profile,profile,←sub_div,←sum_sub_distrib,div_pow]
    exact congrArg (· / (N:ℝ)^2) (squares h p N)
  simp only [weight,he,←sum_div]
  rw [sum_comm]
  refine (div_le_div_of_nonneg_right (sum_le_sum fun j _ => price h j) (sq_nonneg _)).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul,priceStep]
  field_simp
  exact le_rfl

end Moss
end Moat
