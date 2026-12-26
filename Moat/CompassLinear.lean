module

public import Moat.SlantTrig
public import Moat.ShearArc

/-! # A single Newton step for two levels of the moat dispersion
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Compass

open Moat.Chords Moat.Atlas Moat.Shear Moat.Slant
variable {L : ℕ} [NeZero L] {k l q z P : Site L} {o : Bool}
  {u v a b c₀ t x y R α η σ r D e : ℝ}

omit [NeZero L] in
theorem cofactor (hu : |u| ≤ t) (hv : |v| ≤ 3*t)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a*u+b*v| ≤ 4*t := by
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  linarith only [hu,hv,mul_le_of_le_one_left (abs_nonneg u) ha,
    mul_le_of_le_one_left (abs_nonneg v) hb]

omit [NeZero L] in
theorem sine (h : |Chords.c k.1| ≤ 1/4) : 3/4 ≤ |s k.1| := by
  have he := cs k.1
  rw [←sq_abs (s k.1),←sq_abs (Chords.c k.1)] at he
  linarith only [he,pow_le_pow_left₀ (abs_nonneg _) h 2,
    pow_le_of_le_one (abs_nonneg _) (s_range k.1) (by decide : 2 ≠ 0)]

def det (k l : Site L) := s k.1*s l.2-s k.2*s l.1

omit [NeZero L] in
theorem transverse (hα : 0 < α) (h₁ : |Chords.c k.1| ≤ 1/4)
    (h₂ : |s k.2| ≤ α/4) (h₃ : α ≤ |s l.2|) :
    α/2 ≤ |det k l| := by
  have h₄ := mul_le_mul (sine h₁) h₃ hα.le (abs_nonneg _)
  have h₅ := (mul_le_of_le_one_right (abs_nonneg (s k.2)) (s_range l.1)).trans h₂
  rw [←abs_mul] at h₄ h₅
  unfold det
  linarith only [h₄,h₅,abs_sub_abs_le_abs_sub (s k.1*s l.2) (s k.2*s l.1)]

omit [NeZero L] in
theorem solve (hα : 0 < α) (hR : 0 ≤ R) (ht : 8*t ≤ α*R)
    (h₁ : |Chords.c k.1| ≤ 1/4) (h₂ : |s k.2| ≤ α/4) (h₃ : α ≤ |s l.2|)
    (hk : height k ≤ t) (hl : height l ≤ 3*t) :
    ∃ x y, |x| ≤ R ∧ |y| ≤ R ∧
      s k.1*x + s k.2*y = g (momentum k) ∧
      s l.1*x + s l.2*y = -g (momentum l) := by
  let u := g (momentum k)
  let v := g (momentum l)
  have hd := transverse hα h₁ h₂ h₃
  have hd' := (half_pos hα).trans_le hd
  have hp : det k l ≠ 0 := abs_pos.mp hd'
  have hv (i j : ZMod L) : |(s i*u+s j*v)/det k l| ≤ R := by
    rw [abs_div,div_le_iff₀ hd']
    linarith only [ht,mul_le_mul_of_nonneg_left hd hR,
      cofactor (u:=u) (v:=v) hk hl (s_range i) (s_range j)]
  refine ⟨_,_,hv l.2 k.2,le_trans (abs_neg _).le (hv l.1 k.1),?_,?_⟩
  · change s k.1*_+s k.2*_ = u
    field_simp
    unfold det
    ring
  change s l.1*_+s l.2*_ = -v
  field_simp
  unfold det
  ring

end Compass
end Moat
