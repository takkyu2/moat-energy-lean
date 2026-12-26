module

public import Moat.BridgeLine
public import Moat.DiluteSpec

/-! # Explicit scales for a four-patch lower bound at density x⁸
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Octave
set_option exponentiation.threshold 2000
open Moat.Dual Moat.Spectral Moat.Aperture Moat.Side Moat.Seam Moat.Across

variable {L N j m : ℕ} [NeZero L] {ψ : Wave (Site L)} {x τ : ℝ}


def Tiny (x : ℝ) := 0 < x ∧ x ≤ 1/10^400

def start (x : ℝ) := x^6/10^320
def slope (x : ℝ) := x^2/64
def margin (x : ℝ) := x^8/10^12
def coupling : ℝ := 1/10^10

theorem Tiny.one (h : Tiny x) : x ≤ 1 := h.2.trans (by norm_num)

theorem Tiny.sq (h : Tiny x) : x^2 ≤ 1/10^400 :=
  (pow_le_of_le_one h.1.le h.one (by norm_num : 2 ≠ 0)).trans h.2

theorem Tiny.start_pos (h : Tiny x) : 0 < start x := by
  have := h.1
  unfold start
  positivity

theorem Tiny.start_lower (h : Tiny x) : x^8 ≤ start x := by
  have := h.1
  rw [start,show x^8=x^6*x^2 by ring,←mul_one_div]
  exact mul_le_mul_of_nonneg_left (h.sq.trans (by norm_num)) (by positivity)

theorem Tiny.start_upper (h : Tiny x) : start x ≤ x^6 := by
  have := h.1
  exact div_le_self (by positivity) (by norm_num)

theorem Tiny.narrow (h : Tiny x) : 100000000*start x ≤ (slope x)^2 := by
  have := h.1
  unfold start slope
  linarith only [mul_le_mul_of_nonneg_left h.sq (by positivity : 0 ≤ x^4),
    show 0 ≤ x^4 by positivity]

theorem Tiny.gap (h : Tiny x) : 10^4*x^4 ≤ 8*x^2 := by
  have := h.1
  linarith only [mul_le_mul_of_nonneg_left h.sq (by positivity : 0 ≤ x^2),
    show 0 ≤ x^2 by positivity]

theorem parameters (h : Tiny x) (hn : (N:ℝ) = x^8*volume L) (hl : 1 ≤ x^8*L)
    (hj : 3 ≤ 4^j*start x) :
    Bridge.Parameters L N j (slope x) (x^2) (start x) (x^4) (x^4) (margin x) coupling := by
  have hp := h.1
  have hv := volume_pos L
  have hpw {p q : ℕ} (e : p ≤ q) : x^q ≤ x^p :=
    pow_le_pow_of_le_one hp.le h.one e
  refine ⟨⟨by unfold slope; positivity,?_,?_,h.start_pos,?_,?_,?_,?_⟩,
    ?_,?_,?_,le_rfl,hpw (by decide),?_,hj,?_,by unfold coupling;norm_num,?_⟩
  · unfold slope; linarith only [sq_nonneg x]
  · exact h.sq.trans (by norm_num)
  · linarith only [h.start_pos,h.narrow]
  · exact hl.trans (mul_le_mul_of_nonneg_right h.start_lower (Nat.cast_nonneg _))
  · rw [hn,start]
    linarith only [show 0 < x^8*volume L by positivity]
  · rw [hn]
    exact mul_le_mul_of_nonneg_right ((hpw (p:=4) (q:=8) (by decide)).trans_eq (by ring)) hv.le
  · exact le_trans (by apply le_of_eq;ring : (x^2)^4 ≤ x^8) h.start_lower
  · exact h.start_upper.trans_eq (by ring)
  · exact h.start_upper.trans (hpw (by decide))
  · rw [hn]
    exact mul_le_mul_of_nonneg_right (hpw (by decide)) hv.le
  · rw [margin,start]
    linarith only [show 0 ≤ x^8 by positivity]
  · unfold coupling; norm_num

omit [NeZero L] in
theorem wide_grid (h : Tiny x) (hj : 4^j*start x ≤ 12) (hl : 1 ≤ x^16*L) :
    1 ≤ x^4*x^2/4^j*L := by
  have hp := h.1
  refine hl.trans <| mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mpr ?_)
    (Nat.cast_nonneg _)
  have h₁ : (4:ℝ)^j*x^8 ≤ 12 :=
    (mul_le_mul_of_nonneg_left h.start_lower (by positivity)).trans hj
  linarith only [mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ x^8),
    mul_le_mul_of_nonneg_right h.sq (by positivity : 0 ≤ x^6),show 0 ≤ x^6 by positivity]

theorem reach (h : Tiny x) : ∃ j : ℕ, 3 ≤ 4^j*start x ∧ 4^j*start x ≤ 12 := by
  have hp := h.start_pos
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (3/start x) (by norm_num : (1:ℝ) < 4)
  have he : ∃ j : ℕ, 3 ≤ 4^j*start x := ⟨n,((div_lt_iff₀ hp).mp hn).le⟩
  refine ⟨Nat.find he,Nat.find_spec he,?_⟩
  have hh : ∀ j, Nat.find he = j → 4^j*start x ≤ 12 := by
    rintro (_|j) hj
    · rw [pow_zero,one_mul]
      linarith only [h.start_upper,pow_le_one₀ h.1.le h.one (n:=6)]
    have hl := not_le.mp (Nat.find_min he (show j < Nat.find he by omega))
    rw [pow_succ',mul_assoc]
    linarith only [hl]
  exact hh _ rfl

theorem ell_bounds (h : Tiny x) : 1 ≤ ell (x^8) ∧ ell (x^8) ≤ 8/x := by
  have hx := h.1
  rw [ell,one_div,log_inv,log_pow]
  constructor
  · norm_num
    linarith only [log_le_sub_one_of_pos hx,h.2]
  have he := log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [log_inv] at he
  norm_num
  rw [div_eq_mul_inv]
  linarith only [he]

theorem stages (h : Tiny x) (hj : 4^j*start x ≤ 12) :
    (j:ℝ)+1 ≤ 20*ell (x^8) ∧ ((j:ℝ)+1)*x^2 ≤ 1 := by
  have hp := h.1
  have hl : (4:ℝ)^j*x^8 ≤ 12 :=
    (mul_le_mul_of_nonneg_left h.start_lower (by positivity)).trans hj
  have ht := log_le_log (by positivity) hl
  rw [log_mul (by positivity) (by positivity),log_pow] at ht
  have h₁ := log_le_sub_one_of_pos (show (0:ℝ) < 4⁻¹ by norm_num)
  rw [log_inv] at h₁
  have hu : (j:ℝ)+1 ≤ 20*ell (x^8) := by
    have he := (ell_bounds h).1
    rw [ell,one_div,log_inv] at he ⊢
    linarith only [he,ht,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) j),
      log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 12)]
  refine ⟨hu,?_⟩
  have he := hu.trans (mul_le_mul_of_nonneg_left (ell_bounds h).2 (by norm_num))
  rw [←mul_div_assoc,le_div_iff₀ hp] at he
  linarith only [mul_le_mul_of_nonneg_right he hp.le,h.2]

end Octave
end Moat
