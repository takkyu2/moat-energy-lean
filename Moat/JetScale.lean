module

public import Moat.JetMesh

/-! # The small radial scales and the ordered sector at an axis tip
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Jet
open Moat.Chords Moat.SpanPair Moat.Cloud Moat.Pane Moat.Across Moat.Spectral

variable {L : ℕ} [NeZero L] {k q p l z i : Site L} {x y w : ZMod L}
    {u v ρ τ t r d h A B : ℝ} {Z : Finset (Site L)}
    {f m : Site L → ℝ}

variable {δ : ℝ}


structure Scale (L : ℕ) (h t r d τ δ : ℝ) : Prop where
  tau : 0 < τ
  pos : 0 < h
  mesh : 1 ≤ h*L
  inner : h ≤ t
  upper : t ≤ r*τ
  factor : 10^50*r ≤ d
  ratio : d ≤ τ
  top : τ ≤ 1
  small : δ ≤ 1/10^60
  angle : τ ≤ δ
  side : d ≤ δ*τ
  rate : t ≤ δ*(r*τ)
  fine : h ≤ δ*t

omit [NeZero L] in
theorem Scale.tpos (p : Scale L h t r d τ δ) : 0 < t := p.pos.trans_le p.inner

omit [NeZero L] in
theorem Scale.rpos (p : Scale L h t r d τ δ) : 0 < r := by
  exact pos_of_mul_pos_left (p.tpos.trans_le p.upper) p.tau.le

omit [NeZero L] in
theorem Scale.dpos (p : Scale L h t r d τ δ) : 0 < d := by
  linarith only [p.rpos,p.factor]

omit [NeZero L] in
theorem Scale.err (p : Scale L h t r d τ δ) : 0 < δ := p.tau.trans_le p.angle

omit [NeZero L] in
theorem Scale.le (p : Scale L h t r d τ δ) : r ≤ d := by linarith only [p.factor,p.rpos]

omit [NeZero L] in
theorem Scale.tiny (p : Scale L h t r d τ δ) : 10^50*t ≤ τ^2 := by
  have he := mul_le_mul_of_nonneg_right (p.factor.trans p.ratio) p.tau.le
  linarith only [he,p.upper]

omit [NeZero L] in
theorem Scale.low (p : Scale L h t r d τ δ) : t ≤ d :=
  p.upper.trans ((mul_le_of_le_one_right p.rpos.le p.top).trans p.le)

omit [NeZero L] in
theorem Scale.dx (p : Scale L h t r d τ δ) : t/τ ≤ r := (div_le_iff₀ p.tau).mpr p.upper

omit [NeZero L] in
theorem Scale.dy (p : Scale L h t r d τ δ) : (t/τ)^2 ≤ δ*t := by
  have hτ := p.tau
  have ht := p.tpos
  have he := mul_le_mul_of_nonneg_right (p.le.trans p.side) hτ.le
  field_simp
  linarith only [he,p.upper]

omit [NeZero L] in
theorem Scale.tt (p : Scale L h t r d τ δ) : t^2 ≤ δ*t := by
  rw [sq]
  exact mul_le_mul_of_nonneg_right (p.low.trans (p.ratio.trans p.angle)) p.tpos.le

omit [NeZero L] in
theorem Scale.round (p : Scale L h t r d τ δ) : 8/(L:ℝ) ≤ 8*(δ*t) := by
  have h₁ : (1:ℝ) ≤ δ*t*L :=
    p.mesh.trans (mul_le_mul_of_nonneg_right p.fine (Nat.cast_nonneg _))
  by_cases hl : (L:ℝ) = 0
  · rw [hl,mul_zero] at h₁
    norm_num at h₁
  rw [div_le_iff₀ (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hl))]
  linarith only [h₁]

def Chart (d τ t : ℝ) (k q : Site L) :=
  height k ≤ 2*t ∧ height q ≤ 2*t ∧
    |s k.2| ≤ 4*d ∧ τ/2 ≤ |s q.2| ∧ |s q.2| ≤ 32*τ

omit [NeZero L] in
theorem cos_small {v : ℝ} (hl : -1/2 ≤ c x) (hx : |s x| ≤ v) : 1-c x ≤ 2*v^2 := by
  have h₁ := (abs_le.mp (c_range x)).2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at h₂
  nlinarith only [h₂,cs x,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h₁)]

omit [NeZero L] in
theorem axis (ht : height k ≤ 2*t) (ht' : t ≤ 1/4) (hk : |s k.2| ≤ u) :
    |c k.1| ≤ 2*t+2*u^2 := by
  change |c k.1+c k.2-1| ≤ 2*t at ht
  have hp := abs_le.mp ht
  have h₁ := (abs_le.mp (c_range k.1)).2
  have h₂ := (abs_le.mp (c_range k.2)).2
  have hv := cos_small (by linarith : -1/2 ≤ c k.2) hk
  exact abs_le.mpr ⟨by linarith [sq_nonneg u],by linarith⟩

end Jet
end Moat
