module

public import Moat.SideTips

/-! # The second coordinate stays stable even when the first orientation flips
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Crest
open Moat.Chords Moat.Side Moat.Window
variable {L : ℕ} [NeZero L] {k l k' l' : Site L} {t σ d u v D : ℝ}

theorem edge_case (hσ : σ^2=1) (hi : Face σ k) (hj : Face σ l)
    (ht : 0 ≤ t) (hm : mean k.1 l.1 ≤ 1000*t)
    (hk : Thin t k) (hl : Thin t l) (hk' : Thin t k') (hl' : Thin t l')
    (hp : k+l=k'+l') :
    |mean k.2 l.2 - mean k'.2 l'.2| ≤ 546*(6*t) := by
  have he : a (k.1+l.1) ≤ 4*mean k.1 l.1^2 := by
    have ha := (a_range (k.1+l.1)).1
    linarith only [sine_product k.1 l.1,sq_nonneg (a (k.1+l.1)),
      mul_le_mul_of_nonneg_left (geometry hσ hi hj).1 ha]
  have hu := (mean_min hk hl).1
  have hv := (mean_min hk' hl').1
  have ha : mean k'.1 l'.1 ≤ 2000*t := by
    apply le_of_sq_le_sq _ (by positivity)
    have hx := half_mean k'.1 l'.1
    rw [←show k.1+l.1=k'.1+l'.1 from congrArg Prod.fst hp] at hx
    have hh : |mean k.1 l.1| ≤ 1000*t := abs_le.mpr ⟨by linarith,hm⟩
    have hs := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs] at hs
    linarith only [hx,he,hs]
  rw [abs_le]
  constructor <;> linarith only [ht,hm,ha,hu,hv,
    abs_le.mp (mean_near hk hl),abs_le.mp (mean_near hk' hl')]

theorem stable (hσ : σ^2=1) (hi : Face σ k) (hj : Face σ l)
    (ht : 0 ≤ t) (ht' : t ≤ 1/8)
    (hk : Thin t k) (hl : Thin t l) (hk' : Thin t k') (hl' : Thin t l')
    (hp : k+l=k'+l') :
    |mid k.2 l.2 - mid k'.2 l'.2| ≤ 4400*(6*t) ∧
      |half k.2 l.2 ^ 2 - half k'.2 l'.2 ^ 2| ≤ 1100*(6*t) := by
  refine sine_estimate (by positivity) (geometry hσ hi hj).2.2 ?_ (congrArg Prod.snd hp)
  by_cases hm : 1000*t < mean k.1 l.1
  · exact (regular hσ hi hj ht ht' hm hk hl hk' hl' hp).2.2.trans (by linarith)
  exact edge_case hσ hi hj ht (not_lt.mp hm) hk hl hk' hl' hp

end Crest
end Moat
