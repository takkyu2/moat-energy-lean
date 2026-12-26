module

public import Moat.AveragedWindows

/-! # Changing the averaging width without sacrificing its first-order accuracy
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Spectral
open Moat.Dual

variable {L : ℕ} [NeZero L] {I J : Type} [Fintype I] [Fintype J]

open Moat.Chords

def Sized (t : ℝ) (Z : Finset (Site L)) :=
  0 < (Z.card:ℝ) ∧ (∀ z ∈ Z, Tiny t z) ∧ √(volume L/Z.card) ≤ 96/t

variable {t s r δ d σ : ℝ} {Z Y : Finset (Site L)}
variable {N : ℕ} {ψ : Wave (Site L)} {u : Repulsion}
    {M : Family L (Knot δ d) (Knot δ d)}

theorem sized_exists (ht : 0 < t) (ht' : t ≤ 12) (hL : 1 ≤ t*L) :
    ∃ Z : Finset (Site L), Sized t Z := by
  rcases le_total t 1 with he|he
  · obtain ⟨Z,h₁,h₂,h₃,_⟩ := shift_box ht he hL
    exact ⟨Z,h₁,h₂,h₃.trans (div_le_div_of_nonneg_right (by norm_num) ht.le)⟩
  obtain ⟨Z,h₁,h₂,h₃,_⟩ := shift_box (L:=L) zero_lt_one le_rfl
    (by rw [one_mul];exact_mod_cast (NeZero.pos L))
  exact ⟨Z,h₁,fun z hz => ⟨(h₂ z hz).1.trans he,(h₂ z hz).2.trans he⟩,
    h₃.trans ((le_div_iff₀ ht).mpr (by linarith))⟩

theorem Sized.loss (h : Sized t Z) (_ht : 0 < t) (hs : 0 < s) (hl : 1 ≤ s*L) :
    √(((shell L (3*s)).card:ℝ)/Z.card) ≤ 480*√s/t := by
  have hp := volume_pos L
  have he := shell_card (by positivity : 0 ≤ 3*s) (by linarith : 1 ≤ 3*s*L)
  have hz := h.1
  have hm : ((shell L (3*s)).card:ℝ)/Z.card ≤ 25*s*(volume L/Z.card) := by
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith [mul_pos hs hp]) hz.le
  refine (sqrt_le_sqrt hm).trans ?_
  rw [sqrt_mul (by positivity),sqrt_mul (by norm_num : (0:ℝ) ≤ 25),
    show √(25:ℝ) = 5 by rw [show (25:ℝ) = 5^2 by norm_num,sqrt_sq (by norm_num)]]
  exact (mul_le_mul_of_nonneg_left h.2.2 (by positivity)).trans_eq (by ring)

theorem close_price (hψ : State u N ψ) (hm : Free M)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hd : 0 < d) (hd' : d ≤ δ) (hσ : σ^2 = 1)
    (hs : 0 < s) (hs' : s ≤ 12) (hL : 1 ≤ s*L) (hz : Sized s Z) :
    Priced (bundle ψ M (gridPair L σ δ d - smear Z (interpolation L σ δ d))) ψ N
      (shell L s) (400000*lip d*√s) := by
  have hc := lip_pos hd
  have he := difference_price hψ hm hδ hd hd' hσ hs.le hz.1 hz.2.1 (shell L s)
  have hh : (∀ l ∈ shell L (3*s), ∀ q ∈ shell L s,
      (∑ i, ∑ j, |(gridPair L σ δ d - interpolation L σ δ d) i j l q|) ≤ 800*lip d*s) := by
    intro l hl q hq
    have hf : radius l q ≤ 4*s :=
      (add_le_add (show height l ≤ 3*s from mem_shell.mp hl)
        (show height q ≤ s from mem_shell.mp hq)).trans_eq (by ring)
    exact (interp_error hδ hδ' hd hd' hσ l q).trans
      ((mul_le_mul_of_nonneg_left hf (by positivity)).trans_eq (by ring))
  have hf := smear_bound hψ hm hz.1 (by positivity) _ (pushed hz.2.1) hh
  rw [smear_sub] at hf
  refine (he.gap hf).increase ?_
  have ha : 200*s/d ≤ 800*lip d*√s := by
    have hg : s ≤ 4*√s := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,sq_sqrt hs.le]
      nlinarith
    refine le_trans (b:=200*s*lip d)
      ((show 200*s/d = 200*s*(1/d) by ring).trans_le
        (mul_le_mul_of_nonneg_left (lip_big hd (hd'.trans hδ')) (by positivity))) ?_
    linarith only [mul_le_mul_of_nonneg_right hg hc.le]
  have hb : √(((shell L (3*s)).card:ℝ)/Z.card)*(800*lip d*s) ≤
      384000*lip d*√s :=
    (mul_le_mul_of_nonneg_right (hz.loss hs hs hL) (by positivity)).trans_eq
      (by field_simp;ring)
  linarith only [ha,hb,mul_pos hc (sqrt_pos.mpr hs)]

theorem Sized.motion (hψ : State u N ψ) (hm : Free M)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hd : 0 < d) (hd' : d ≤ δ) (hσ : σ^2 = 1)
    (hs : 0 < s) (hL : 1 ≤ s*L) (ht : 0 < t) (ht' : t ≤ s)
    (hr : 0 < r) (hrt : r ≤ 4*t) (hz : Sized t Z) (hy : Sized r Y) :
    Priced (bundle ψ M (smear Z (interpolation L σ δ d - smear Y (interpolation L σ δ d))))
      ψ N (shell L s) (1600000*lip d*√s) := by
  have hc := lip_pos hd
  have hm' (k : Site L) (_hk : k ∈ shell L s) (z : Site L) (h : z ∈ Z) :
      k+z ∈ shell L (3*s) := pushed (Z:=Z) (t:=s)
        (fun w hw => ⟨(hz.2.1 w hw).1.trans ht',(hz.2.1 w hw).2.trans ht'⟩) _ _hk _ h
  have h₀ := smear_bound hψ hm hz.1 (show 0 ≤ 800*lip d*r by positivity)
    (interpolation L σ δ d - smear Y (interpolation L σ δ d)) hm'
    (fun l _ q _ => interp_avg hδ hδ' hd hd' hσ hy.1 hy.2.1 l q)
  refine h₀.increase ?_
  refine (mul_le_mul_of_nonneg_right (hz.loss ht hs hL) (by positivity)).trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ ht]
  linarith only [mul_le_mul_of_nonneg_right hrt (show 0 ≤ lip d*√s by positivity),
    show 0 < lip d*√s*t by positivity]

theorem shift_compare (hψ : State u N ψ) (hm : Free M)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hd : 0 < d) (hd' : d ≤ δ) (hσ : σ^2 = 1)
    (hs : 0 < s) (hL : 1 ≤ s*L) (ht : 0 < t) (ht' : 4*t ≤ s)
    (hz : Sized t Z) (hy : Sized (4*t) Y) :
    Priced (bundle ψ M (smear Y (interpolation L σ δ d) - smear Z (interpolation L σ δ d)))
      ψ N (shell L s) (3200000*lip d*√s) := by
  rw [smear_difference]
  exact ((Sized.motion hψ hm hδ hδ' hd hd' hσ hs hL (by positivity) ht'
    ht (by linarith) hy hz).subtract
    (Sized.motion hψ hm hδ hδ' hd hd' hσ hs hL ht (by linarith)
      (by positivity) le_rfl hz hy)).increase (le_of_eq (by ring))

theorem nested_compare (hψ : State u N ψ) (hm : Free M)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hd : 0 < d) (hd' : d ≤ δ) (hσ : σ^2 = 1)
    (hs : 0 < s) (hs' : s ≤ 12) (ht : 0 < t) (hL : 1 ≤ t*L) (hz : Sized t Z)
    (j : ℕ) (hj : 4^j*t ≤ s) (hy : Sized (4^j*t) Y) :
    Priced (bundle ψ M (smear Y (interpolation L σ δ d) - smear Z (interpolation L σ δ d)))
      ψ N (shell L s) ((j+1)*3200000*lip d*√s) := by
  induction j generalizing Y with
  | zero =>
    rw [pow_zero,one_mul] at hy hj
    rw [smear_difference]
    have hl := hL.trans (mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg L))
    exact ((Sized.motion hψ hm hδ hδ' hd hd' hσ hs hl ht hj ht (by linarith) hy hz).subtract
      (Sized.motion hψ hm hδ hδ' hd hd' hσ hs hl ht hj ht (by linarith) hz hy)).increase
        (le_of_eq (by push_cast;ring))
  | succ j ih =>
    rw [pow_succ',mul_assoc] at hj hy
    have h₀ : 0 < 4^j*t := by positivity
    have h₁ : t ≤ 4^j*t := le_mul_of_one_le_left ht.le (one_le_pow₀ (by norm_num))
    have h₂ : 4^j*t ≤ s := by linarith
    have h₃ := hL.trans (mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg L))
    obtain ⟨X,hx⟩ := sized_exists h₀ (h₂.trans hs') h₃
    have he := shift_compare hψ hm hδ hδ' hd hd' hσ hs
      (h₃.trans (mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg L))) h₀ hj hx hy
    exact (he.gap (ih h₂ hx)).increase (le_of_eq (by push_cast;ring))

theorem nested_price (hψ : State u N ψ) (hm : Free M)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hd : 0 < d) (hd' : d ≤ δ) (hσ : σ^2 = 1)
    (ht : 0 < t) (hL : 1 ≤ t*L) (hz : Sized t Z)
    (j : ℕ) (hj : 4^j*t ≤ 12) :
    Priced (bundle ψ M (gridPair L σ δ d - smear Z (interpolation L σ δ d)))
      ψ N (shell L (4^j*t)) ((j+1)*4000000*lip d*√(4^j*t)) := by
  have hs : 0 < 4^j*t := by positivity
  have hl := hL.trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left ht.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n:=j)))
    (Nat.cast_nonneg L))
  obtain ⟨Y,hy⟩ := sized_exists hs hj hl
  have he := close_price hψ hm hδ hδ' hd hd' hσ hs hj hl hy
  have hf := nested_compare hψ hm hδ hδ' hd hd' hσ hs hj ht hL hz j le_rfl hy
  refine (he.gap hf).increase ?_
  have hp := mul_nonneg (lip_pos hd).le (sqrt_nonneg (4^j*t))
  linarith only [hp,mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) hp]

end Spectral
end Moat
