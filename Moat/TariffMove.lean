module

public import Moat.Tariff

/-! # An extremal offset for the exact smoothed complement
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tariff
open MeasureTheory Moat.Contour Moat.Atlas
variable {L : ℕ} [NeZero L] {i j : ZMod L} {k q : Site L} {e : Arc}
    {α δ ε η A B C d ρ w a b c r t x y z u v : ℝ}
open Moat.Chords Moat.Shear Moat.Spectral Moat.Fiber Moat.Sill
variable {m f μ : Site L → ℝ} {o : Bool} {Z Y W : Finset (Site L)}
    {s D R : ℝ}

theorem witness {T : Type} [Fintype T] {μ : T → ℝ} (hp : ∀ t, 0 ≤ μ t)
    (hm : ∑ t, μ t = 1) (f : T → ℝ) :
    ∃ t, μ t ≠ 0 ∧ (∑ i, μ i * f i)^2 ≤ (f t)^2 := by
  by_contra! hn
  obtain ⟨t,ht,h⟩ := exists_ne_zero_of_sum_ne_zero (hm.trans_ne one_ne_zero)
  apply (Ray.mean_sq hp hm f).not_gt
  calc
    _ < ∑ i, μ i * (∑ i, μ i * f i)^2 := by
      apply sum_lt_sum
      · intro i _
        by_cases hi : μ i = 0
        · simp [hi]
        exact mul_le_mul_of_nonneg_left (hn i hi).le (hp i)
      · exact ⟨t,ht,mul_lt_mul_of_pos_left (hn t h) (lt_of_le_of_ne (hp t) h.symm)⟩
    _ = _ := by rw [←sum_mul,hm,one_mul]

theorem extremal (hp : ∀ t, 0 ≤ μ t) (hm : ∑ t, μ t = 1)
    (k : Site L) (U : Bool → Site L → ℝ) (o : Bool) :
    ∃ t, μ t ≠ 0 ∧ (rest μ band U o k)^2 ≤ (1-band k*U o (k+t))^2 := by
  have he := witness hp hm (fun t => 1-band k*U o (k+t))
  simpa only [mul_sub,mul_one,mul_left_comm (μ _) (band k),sum_sub_distrib,←mul_sum,
    hm,rest,Ray.weighted] using he

omit [NeZero L] in
theorem shift (k q : Site L) : |band k - band q| ≤ gap k q := by
  change |Chords.c k.1+Chords.c k.2-1-(Chords.c q.1+Chords.c q.2-1)| ≤ _
  rw [gap,stepDist,stepDist,abs_le]
  constructor <;> linarith only [le_abs_self (Chords.c k.1-Chords.c q.1),
    le_abs_self (Chords.c k.2-Chords.c q.2),neg_le_abs (Chords.c k.1-Chords.c q.1),
    neg_le_abs (Chords.c k.2-Chords.c q.2),abs_nonneg (Chords.s k.1-Chords.s q.1),
    abs_nonneg (Chords.s k.2-Chords.s q.2)]

omit [NeZero L] in
theorem nearby (hw : 0 < w) (hw' : w ≤ 1)
    (hd : 2*δ ≤ 1) (hd' : 4*δ ≤ α) (hd'' : 2*δ ≤ ρ)
    (hk : Far α B w k) (hq : gap q k ≤ 2*(δ*w)) (o : Bool) :
    Far (α/2) (B+1) w q ∧ |jac o q-jac o k| ≤ ρ ∧ |band q/w-band k/w| ≤ ρ := by
  have he : gap q k ≤ w := hq.trans (by linarith only [mul_le_mul_of_nonneg_right hd hw.le])
  have h₀ := gap_nonneg q k
  have h₁ : gap q k ≤ 2*δ := by
    have ht := nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_right (h₀.trans hq)
      (by norm_num : (0:ℝ) < 2)) hw
    exact hq.trans (by linarith only [mul_le_of_le_one_right ht hw'])
  refine ⟨⟨fun b => ?_,by linarith only [change_g q k,hk.2,he]⟩,?_,?_⟩
  · linarith only [hk.1 b,(perturb b q k).1,gap_comm q k,h₁,hd']
  · rw [abs_le]
    constructor <;> linarith only [(perturb o q k).1,(perturb o k q).1,gap_comm q k,h₁,hd'']
  rw [←sub_div,abs_div,abs_of_pos hw,div_le_iff₀ hw]
  linarith only [shift q k,hq,mul_le_mul_of_nonneg_right hd'' hw.le]

end Tariff
end Moat
