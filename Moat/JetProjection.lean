module

public import Moat.JetScale

/-! # A single momentum-preserving step onto the two transverse arms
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


def normal (k : Site L) := s k.1 * G k
def numerator (k q : Site L) := G q + s q.1 * normal k
def pull (k q : Site L) := numerator k q / s q.2

omit [NeZero L] in
theorem normal_bound (k : Site L) : |normal k| ≤ height k := by
  rw [normal,abs_mul,abs_G]
  exact mul_le_of_le_one_left (height_nonneg _) (s_range _)

omit [NeZero L] in
theorem num_bound (k q : Site L) : |numerator k q| ≤ height q + height k := by
  refine (abs_add_le ..).trans (add_le_add le_rfl ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (s_range _)).trans (normal_bound _)

omit [NeZero L] in
theorem pull_bound (hc : Chart d τ t k q) (hτ : 0 < τ) : |pull k q| ≤ 8*t/τ := by
  rw [pull,abs_div]
  refine (div_le_div_of_nonneg_right (num_bound k q) (abs_nonneg _)).trans ?_
  have hh := hc.2.2.2.1
  refine (div_le_div_of_nonneg_left (add_nonneg (height_nonneg _) (height_nonneg _))
    (half_pos hτ) hh).trans ?_
  field_simp
  linarith only [hc.1,hc.2.1]

omit [NeZero L] in
theorem pull_exact (hc : Chart d τ t k q) (hτ : 0 < τ) :
    s q.2*pull k q = G q + s q.1*normal k := by
  have hg : s q.2 ≠ 0 := abs_pos.mp ((half_pos hτ).trans_le hc.2.2.2.1)
  rw [pull,mul_div_cancel₀ _ hg,numerator]

structure Correction (k q z : Site L) (u v : ℝ) : Prop where
  hx : Travel z.1 u
  hy : Travel z.2 v
  ax : |u| ≤ |normal k|
  ay : |v| ≤ |pull k q|
  ex : |u-normal k| ≤ 8/L
  ey : |v+pull k q| ≤ 8/L

theorem correct (hs : Scale L h t r d τ δ) (hc : Chart d τ t k q) :
    ∃ (z : Site L) (u v : ℝ), Correction k q z u v := by
  have hx : |normal k| ≤ 1 := (normal_bound _).trans
    (by linarith only [hc.1,hs.low,hs.ratio,hs.angle,hs.small])
  have hy : |-pull k q| ≤ 1 := by
    rw [abs_neg]
    refine (pull_bound hc hs.tau).trans ?_
    rw [show 8*t/τ=8*(t/τ) by ring]
    linarith only [hs.dx,hs.le,hs.ratio,hs.angle,hs.small]
  obtain ⟨x,u,hx₁,hx₂,hx₃⟩ := travel L hx
  obtain ⟨y,v,hy₁,hy₂,hy₃⟩ := travel L hy
  rw [abs_neg] at hy₂
  rw [sub_neg_eq_add] at hy₃
  exact ⟨(x,y),u,v,hx₁,hy₁,hx₂,hy₂,hx₃,hy₃⟩

omit [NeZero L] in
theorem Correction.small (hz : Correction k q z u v)
    (hc : Chart d τ t k q) (hτ : 0 < τ) :
    |u| ≤ 2*t ∧ |v| ≤ 8*(t/τ) :=
  ⟨hz.ax.trans ((normal_bound _).trans hc.1),
    hz.ay.trans ((pull_bound hc hτ).trans_eq (by ring))⟩

omit [NeZero L] in
theorem Correction.errors (hz : Correction k q z u v) (hs : Scale L h t r d τ δ)
    (hc : Chart d τ t k q) : 2*u^2+2*v^2 ≤ 136*(δ*t) := by
  have he := (hz.small hc hs.tau)
  have hx := pow_le_pow_left₀ (abs_nonneg _) he.1 2
  have hy := pow_le_pow_left₀ (abs_nonneg _) he.2 2
  rw [sq_abs,mul_pow] at hx hy
  linarith only [hx,hy,hs.tt,hs.dy]

omit [NeZero L] in
theorem near_linear (hs : Scale L h t r d τ δ) (hc : Chart d τ t k q) :
    |G k - s k.1*normal k| ≤ 68*(δ*t) := by
  have he := axis hc.1 (by linarith only [hs.low,hs.ratio,hs.angle,hs.small]) hc.2.2.1
  have hv : (c k.1)^2 ≤ 34*δ := by
    have hh := pow_le_of_le_one (abs_nonneg _) (c_range k.1) (by decide : 2 ≠ 0)
    rw [sq_abs] at hh
    have ht := pow_le_of_le_one hs.dpos.le (hs.ratio.trans hs.top) (by decide : 2 ≠ 0)
    linarith only [he,hh,ht,hs.low,hs.ratio,hs.angle]
  rw [normal,show G k-s k.1*(s k.1*G k) = (c k.1)^2 * G k by
    linear_combination -G k * cs k.1,abs_mul,abs_of_nonneg (sq_nonneg _),abs_G]
  exact (mul_le_mul hv hc.1 (height_nonneg _)
    (by have := hs.err;positivity)).trans_eq (by ring)

theorem Correction.near (hz : Correction k q z u v) (hs : Scale L h t r d τ δ)
    (hc : Chart d τ t k q) : height (k+z) ≤ 244*(δ*t) := by
  have he := (abs_le.mp ((taylor k hz.hx hz.hy).trans (hz.errors hs hc)))
  have hb := abs_le.mp (near_linear hs hc)
  have hx : |s k.1*(u-normal k)| ≤ 8*(δ*t) := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (s_range _)).trans (hz.ex.trans hs.round)
  have hy : |s k.2*v| ≤ 32*(δ*t) := by
    rw [abs_mul]
    have ht := hs.tpos
    have hτ := hs.tau
    refine (mul_le_mul (hc.2.2.1.trans (mul_le_mul_of_nonneg_left hs.side (by norm_num)))
      (hz.small hc hτ).2 (abs_nonneg _) (by have := hs.err;positivity)).trans_eq ?_
    field_simp
    ring
  rw [←abs_G,abs_le]
  constructor <;> linarith only [he.1,he.2,hb.1,hb.2,(abs_le.mp hx).1,(abs_le.mp hx).2,
    (abs_le.mp hy).1,(abs_le.mp hy).2]

theorem Correction.far (hz : Correction k q z u v) (hs : Scale L h t r d τ δ)
    (hc : Chart d τ t k q) : height (q-z) ≤ 152*(δ*t) := by
  have he := taylor (z:= -z) q hz.hx.neg hz.hy.neg
  rw [←sub_eq_add_neg,neg_sq,neg_sq] at he
  have ht := abs_le.mp (he.trans (hz.errors hs hc))
  have hx : |s q.1*(u-normal k)| ≤ 8*(δ*t) := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (s_range _)).trans (hz.ex.trans hs.round)
  have hy : |s q.2*(v+pull k q)| ≤ 8*(δ*t) := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (s_range _)).trans (hz.ey.trans hs.round)
  rw [←abs_G,abs_le]
  constructor <;> linarith only [ht.1,ht.2,pull_exact hc hs.tau,
    (abs_le.mp hx).1,(abs_le.mp hx).2,(abs_le.mp hy).1,(abs_le.mp hy).2]

theorem project (hs : Scale L h t r d τ δ) (hc : Chart d τ t k q) :
    ∃ (z : Site L) (u v : ℝ), Correction k q z u v ∧ k+z+(q-z) = k+q ∧
      radius (k+z) (q-z) ≤ 396*(δ*t) := by
  obtain ⟨z,u,v,hz⟩ := correct hs hc
  exact ⟨z,u,v,hz,by abel,(add_le_add (hz.near hs hc) (hz.far hs hc)).trans_eq (by ring)⟩

end Jet
end Moat
