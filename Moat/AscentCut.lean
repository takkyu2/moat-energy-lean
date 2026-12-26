module

public import Moat.AscentMesh

/-! # Fixed compact cuts preceding the density limit
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace Ascent
open Contour
variable {R B : ℕ} {x z r K β τ δ M C I κ c χ d : ℝ}

open Tube Atlas

structure Cuts (r β K τ M C : ℝ) : Prop where
  rho : 0 < r
  lt : r < 1
  beta : 0 < β
  beta' : β ≤ 1/3
  part : r*phaseI ≤ π * ∑ e : Arc, ∫ z in core β, integrand e z
  cut : 1 ≤ K
  mass : r*π ≤ ∫ u in Atlas.cut K, profile u
  ample : 4*(K+1) ≤ M*margin β
  wide : K+4 ≤ C*margin β
  tol : 0 < τ
  tol' : τ ≤ 1/2
  trim : 3*K*τ ≤ 1
  prec : r*(1+6*τ) ≤ 1

theorem cuts (hr : 0 < r) (hr' : r < 1) :
    ∃ β K τ M C, Cuts r β K τ M C := by
  obtain ⟨β,hp,hq,hi⟩ := interiors hr'
  obtain ⟨K,hk,hj⟩ := cutoff hr'
  have hk' : 0 < K := by linarith
  have hδ := margin_pos hp
  let τ := (1-r)/(10*K)
  have he : 0 < τ := div_pos (sub_pos.mpr hr') (by positivity)
  have ha : 10*K*τ = 1-r := by unfold τ;field_simp
  have ht := le_mul_of_one_le_left he.le hk
  refine ⟨β,K,τ,4*(K+1)/margin β,(K+4)/margin β,
    hr,hr',hp,hq,hi,hk,hj,?_,?_,he,?_,?_,?_⟩
  · rw [div_mul_cancel₀ _ hδ.ne']
  · rw [div_mul_cancel₀ _ hδ.ne']
  · linarith only [hr,ha,ht]
  · linarith only [hr,ha]
  · linarith only [ha,ht,he,mul_le_of_le_one_left he.le hr'.le]

namespace Cuts
variable (q : Cuts r β K τ M C)
include q

theorem axis : 0 < margin β := margin_pos q.beta

theorem axis' : margin β ≤ 1 := (margin_le q.beta q.beta').trans (by norm_num)

theorem big : 1 ≤ M := by
  have hp : 0 < M := pos_of_mul_pos_left (lt_of_lt_of_le (by linarith [q.cut]) q.ample) q.axis.le
  linarith only [q.ample,q.cut,mul_le_of_le_one_right hp.le q.axis']

theorem slope : 1 ≤ C := by
  have hp : 0 < C := pos_of_mul_pos_left (lt_of_lt_of_le (by linarith [q.cut]) q.wide) q.axis.le
  linarith only [q.wide,q.cut,mul_le_of_le_one_right hp.le q.axis']

theorem frames :
    ∀ᶠ z : ℝ in atTop, ∀ {x R B}, Layout x z R B → ∀ y, width x z ≤ y → y ≤ broad x z →
      Frame B β K r τ M y := by
  have hδ := q.axis
  have hτ := q.tol
  have hm := q.big
  have hd : 0 < τ*margin β/2 := by positivity
  filter_upwards [eventually_price (a:=16) hd,eventually_price (a:=M^2) hd] with z hu hv
  intro x R B s y hy hy'
  have hp := s.width_pos.trans_le hy
  have hx := s.pos
  have hz := s.zpos
  have hM : M^2*y ≤ τ*margin β/2 :=
    (mul_le_mul_of_nonneg_left hy' (sq_nonneg _)).trans
      (s.toZone.gain₂ (sq_nonneg _) hv (by decide))
  have hq : M ≤ M^2 := by nlinarith
  refine ⟨dvd_trans (by decide : 2 ∣ 4) s.block,q.beta,q.beta',q.cut,q.rho,q.lt,
    hτ,by linarith only [q.tol'],?_,q.ample,hp,?_,?_⟩
  · linarith only [q.prec,mul_pos q.rho hτ]
  · linarith only [mul_le_mul_of_nonneg_right hq hp.le,hM,hd]
  · linarith only [mul_le_mul_of_nonneg_right hM hp.le,s.fine hd hu,
      mul_le_mul_of_nonneg_left hy hd.le]

end Cuts
end Ascent
end Moat
