module

public import Moat.CrestMass
public import Moat.Ascent

/-! # Bounds at angular and radial tip scales
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Crest
open Moat.Chords Moat.Side Moat.Window
variable {L : ℕ} [NeZero L] {k l k' l' : Site L} {t σ d u v D : ℝ}
open Moat.Spectral Moat.Localized Moat.Dual
variable {N : ℕ} {ψ : Wave (Site L)} {rep : Repulsion} {Z Y S T R : Finset (Site L)}
    {a b c e r h : ℝ}
open Moat.Ascent
variable {x z C H δ θ m : ℝ}
def angular (δ x z : ℝ) := δ*x*z
def depth (H x z : ℝ) := H*x^3/z

theorem width_pos (p : Zone x z) (hd : 0 < δ) : 0 < angular δ x z :=
  mul_pos (mul_pos hd p.pos) p.zpos

theorem depth_pos (p : Zone x z) (hH : 1 ≤ H) : 0 < depth H x z :=
  div_pos (mul_pos (zero_lt_one.trans_le hH) (pow_pos p.pos _)) p.zpos

theorem deep (p : Zone x z) (hH : 1 ≤ H) : x^4 ≤ depth H x z := by
  rw [depth,le_div_iff₀ p.zpos,show x^4*z = (x*z^1)*x^3 by ring]
  exact mul_le_mul_of_nonneg_right ((p.use (by decide : 1 ≤ 100)).trans hH)
    (pow_nonneg p.pos.le _)

theorem depth_root (p : Zone x z) (hH : 1 ≤ H) : √(depth H x z) ≤ H*x := by
  have hx := p.pos
  have hh := zero_lt_one.trans_le hH
  rw [sqrt_le_iff,depth,div_le_iff₀ p.zpos]
  refine ⟨by positivity,?_⟩
  have he : x ≤ H*z := p.tiny.trans (one_le_mul_of_one_le_of_one_le hH p.one)
  linarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ H*x^2)]

theorem area_root (p : Zone x z) (hH : 1 ≤ H) (_hd : 0 < δ) (hd' : δ ≤ 1) :
    √(depth H x z)*√(angular δ x z) ≤ H*x^2 := by
  have hx := p.pos
  have hz := p.zpos
  have hh := zero_lt_one.trans_le hH
  rw [←sqrt_mul (depth_pos p hH).le,sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [depth,angular]
  field_simp
  linarith

theorem ratio_root (p : Zone x z) (hH : 1 ≤ H) (hd : 0 < δ) (hd' : δ ≤ 1) :
    √(angular δ x z)/√(depth H x z) ≤ z/x := by
  have hx := p.pos
  have hz := p.zpos
  have ht := depth_pos p hH
  have h := width_pos p hd
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow,div_pow,sq_sqrt ht.le,sq_sqrt h.le,div_le_div_iff₀ ht (by positivity),
    depth,angular]
  field_simp
  linarith

theorem fourth_root (p : Zone x z) (hH : 1 ≤ H) :
    x ≤ √√(depth H x z) := by
  have he := sqrt_le_sqrt (sqrt_le_sqrt (deep p hH))
  rwa [show x^4 = (x^2)^2 by ring,sqrt_sq (sq_nonneg _),sqrt_sq p.pos.le] at he

end Crest
end Moat
