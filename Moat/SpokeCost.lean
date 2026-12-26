module

public import Moat.RibbonEnergy
public import Moat.RibbonDrift

/-! # The scale choice and its commutator and normal costs on the central shell
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Spoke
open Moat.Chords Moat.Cloud Moat.Pane Moat.Across Moat.Spectral Moat.SpanPair
open Moat.Dual Moat.Localized Moat.Aperture Moat.Prism Moat.Glide

variable {L : ℕ} [NeZero L] {k q z i l : Site L}
    {Z Y S R D : Finset (Site L)} {r d t h τ δ a b A B C : ℝ}
    {f g m : Site L → ℝ} {F J : Site L → Site L → ℝ}
    {ψ : Wave (Site L)} {M : Family L Unit (Site L)}

open Moat.Jet

open Moat.Ribbon
variable {j n : ℕ} {K : Square L}


structure Slice (L : ℕ) (h t r d τ : ℝ) : Prop where
  pos : 0 < h
  mesh : 1 ≤ h*L
  inner : h ≤ t
  outer : t ≤ r*τ
  factor : 10^50*r ≤ d
  ratio : d ≤ τ
  top : τ ≤ 1
  tau : 0 < τ

omit [NeZero L] in
theorem Slice.tpos (p : Slice L h t r d τ) : 0 < t := p.pos.trans_le p.inner

omit [NeZero L] in
theorem Slice.rpos (p : Slice L h t r d τ) : 0 < r :=
  pos_of_mul_pos_left (p.tpos.trans_le p.outer) p.tau.le

omit [NeZero L] in
theorem Slice.dpos (p : Slice L h t r d τ) : 0 < d := by
  linarith only [p.rpos,p.factor]

omit [NeZero L] in
theorem Slice.layer (p : Slice L h t r d τ) : Layer L r t :=
  ⟨p.tpos,p.outer.trans (mul_le_of_le_one_right p.rpos.le p.top),
    by linarith only [p.factor,p.ratio,p.top],
    p.mesh.trans (mul_le_mul_of_nonneg_right p.inner (Nat.cast_nonneg _))⟩

omit [NeZero L] in
theorem Slice.tiny (p : Slice L h t r d τ) : 10^28*t ≤ τ^2 := by
  have he := mul_le_mul_of_nonneg_right (p.factor.trans p.ratio) p.tau.le
  linarith only [he,p.outer,p.tpos]

def angular (d τ : ℝ) := √τ + √(d/τ)

def radial (h t r τ : ℝ) := √t/√(r*τ) + √h/√t

def loss (h t r d τ : ℝ) := angular d τ + radial h t r τ

omit [NeZero L] in
theorem loss_pos (ht : 0 < τ) : 0 < loss h t r d τ := by
  unfold loss angular radial;positivity

omit [NeZero L] in
theorem Slice.fine (p : Slice L h t r d τ) (he : loss h t r d τ ≤ 1/10^30) :
    Scale L h t r d τ ((loss h t r d τ)^2) := by
  have ht := p.tpos
  have hτ := p.tau
  have hd := p.dpos
  have hr := p.rpos
  have hh := p.pos
  have ha := loss_pos (h:=h) (d:=d) (r:=r) (t:=t) hτ
  have h₁ : √τ ≤ loss h t r d τ := by
    unfold loss angular radial; linarith only [sqrt_nonneg (d/τ),
      show 0 ≤ √t/√(r*τ) by positivity,show 0 ≤ √h/√t by positivity]
  have h₂ : √(d/τ) ≤ loss h t r d τ := by
    unfold loss angular radial; linarith only [sqrt_nonneg τ,
      show 0 ≤ √t/√(r*τ) by positivity,show 0 ≤ √h/√t by positivity]
  have h₃ : √t/√(r*τ) ≤ loss h t r d τ := by
    unfold loss angular radial; linarith only [sqrt_nonneg τ,sqrt_nonneg (d/τ),
      show 0 ≤ √h/√t by positivity]
  have h₄ : √h/√t ≤ loss h t r d τ := by
    unfold loss angular radial; linarith only [sqrt_nonneg τ,sqrt_nonneg (d/τ),
      show 0 ≤ √t/√(r*τ) by positivity]
  refine ⟨hτ,hh,p.mesh,p.inner,p.outer,p.factor,p.ratio,p.top,
    (pow_le_pow_left₀ ha.le he 2).trans (by norm_num),?_,?_,?_,?_⟩
  · simpa only [sq_sqrt hτ.le] using pow_le_pow_left₀ (sqrt_nonneg _) h₁ 2
  · rw [←div_le_iff₀ hτ]
    simpa only [sq_sqrt (by positivity : 0 ≤ d/τ)] using pow_le_pow_left₀ (sqrt_nonneg _) h₂ 2
  · rw [←div_le_iff₀ (by positivity : 0 < r*τ)]
    simpa only [div_pow,sq_sqrt ht.le,sq_sqrt (by positivity : 0 ≤ r*τ)] using
      pow_le_pow_left₀ (by positivity) h₃ 2
  rw [←div_le_iff₀ ht]
  simpa only [div_pow,sq_sqrt ht.le,sq_sqrt hh.le] using pow_le_pow_left₀ (by positivity) h₄ 2

variable {u : ℝ}

def cost (ψ : Wave (Site L)) (R : Finset (Site L)) (h t r τ u : ℝ) :=
  t*√(volume L/τ) + u*(t/(r*τ))*√(fund ψ h R)

theorem rank_price (p : Slice L h t r d τ) (ψ : Wave (Site L)) (R : Finset (Site L)) :
    Relay.rankFee L r t (occ ψ R) ≤ r*τ*√(volume L/τ) + √(fund ψ h R) := by
  have hτ := p.tau
  have ht := p.tpos
  have hr := p.rpos
  have hv := volume_pos L
  refine add_le_add ?_ (budget ..)
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_sqrt (by positivity),mul_pow,sq_sqrt (by positivity)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p.outer hr.le) hv.le).trans_eq
    (by field_simp)

theorem cost_pos (ht : 0 < t) (hr : 0 < r) (hτ : 0 < τ) (hu : 0 ≤ u) :
    0 ≤ cost ψ R h t r τ u := by unfold cost;positivity

theorem rank_scaled (p : Slice L h t r d τ) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (ψ : Wave (Site L)) (R : Finset (Site L)) :
    u^2*t/(r*τ)*Relay.rankFee L r t (occ ψ R) ≤ cost ψ R h t r τ u := by
  have ht := p.tpos
  have hr := p.rpos
  have hτ := p.tau
  refine (mul_le_mul_of_nonneg_left (rank_price p ψ R) (by positivity :
    0 ≤ u^2*t/(r*τ))).trans ?_
  rw [cost,mul_add,←mul_assoc,div_mul_cancel₀ _ (by positivity)]
  have hx := pow_le_of_le_one hu hu' (by decide : (2:ℕ) ≠ 0)
  refine add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left ht.le (hx.trans hu')) (sqrt_nonneg _)) ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hx (by positivity)) (sqrt_nonneg _)

theorem price_scaled (p : Slice L h t r d τ) (hu : 0 < u) (hu' : u ≤ 1)
    (ψ : Wave (Site L)) (R : Finset (Site L)) :
    u^2*t/(r*τ)*price ψ h R τ t (u^2*t) ≤ 2*cost ψ R h t r τ u := by
  have ht := p.tpos
  have hr := p.rpos
  have hτ := p.tau
  have he : √t ≤ τ := by
    apply sqrt_le_iff.mpr
    exact ⟨hτ.le,by linarith only [p.tiny,ht]⟩
  have hv : Prism.span τ t ≤ 2*√t := by
    have h₀ : t ≤ √t*τ := (mul_self_sqrt ht.le).symm.le.trans
      (mul_le_mul_of_nonneg_left he (sqrt_nonneg _))
    rw [Prism.span,two_mul]
    exact add_le_add le_rfl ((div_le_iff₀ hτ).mpr h₀)
  have hx := pow_le_of_le_one hu.le hu' (by decide : (2:ℕ) ≠ 0)
  have h₁ : u^2*t/(r*τ) ≤ 1 := (div_le_one (by positivity)).mpr
    ((mul_le_of_le_one_left ht.le (hx.trans hu')).trans p.outer)
  rw [Prism.price,cost,mul_add,mul_add (2:ℝ)]
  refine add_le_add ((mul_le_of_le_one_left (by positivity) h₁).trans
    (le_mul_of_one_le_left (by positivity) (by norm_num))) ?_
  rw [←mul_assoc,←mul_assoc (2:ℝ),sqrt_mul (sq_nonneg _),sqrt_sq hu.le]
  apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hv (by positivity :
    0 ≤ u*√t)) (by positivity : 0 ≤ u^2*t/(r*τ))).trans_eq ?_
  field_simp

end Spoke
end Moat
