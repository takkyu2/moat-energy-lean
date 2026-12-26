module

public import Moat.DoubleLimit

/-! # Variational secants for arbitrary choices in a degenerate ground space
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Filter Topology Real
open scoped ComplexConjugate InnerProductSpace

open Contour
namespace Contact

variable {u v : Coupling}

theorem ground_slope (s : Family u) (v : Coupling) (p : Index) :
    value (rep v) p - value (rep u) p ≤ (v.val-u.val)/2 * sitePairs s p := by
  have h := (s p).property
  have ht := trial (State.mk h.1.fixed (fits_finite v.val v.property _) h.1.unit)
  rw [value,value,box_val,box_val,h.2,←sub_div,sitePairs,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (volume_pos _).le
  simp only [form,rep,Repulsion.strength] at *
  linarith only [ht]

theorem secant_upper (s : Family u) (v : Coupling) :
    ∀ᶠ p in dilute, gap (rep u) (rep v) p ≤ (v.val-u.val)/2 * response s p := by
  filter_upwards [positive] with p hp
  rw [gap,response,←mul_div_assoc]
  exact div_le_div_of_nonneg_right (ground_slope s v p) hp.le

theorem secant_lower (u : Coupling) (s : Family v) :
    ∀ᶠ p in dilute, (v.val-u.val)/2 * response s p ≤ gap (rep u) (rep v) p := by
  filter_upwards [secant_upper s u] with p hp
  rw [gap_neg]
  linarith only [hp]

theorem pairs_anti (h : u.val < v.val) (s : Family u) (t : Family v) (p : Index) :
    sitePairs t p ≤ sitePairs s p := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
  linarith only [ground_slope s v p,ground_slope t u p]

def half (u : Coupling) : Coupling := ⟨u.val/2,half_pos u.property⟩

theorem pair_bound (u : Coupling) {n : ℝ} (hn : 0 < n) (hn' : n < 1/2)
    (s : Family u) {A : ℝ} (hA : 432 * reduced (rep u) n / u.val^2 < A) :
    ∀ᶠ b in boxes n, sitePairs s (n,b) < A := by
  have h₁ := box_limit (rep u) hn (by linarith)
  have h₂ := box_limit (rep (half u)) hn (by linarith)
  have hu := u.property
  have hc := Crush.compare_reduced (half_pos hu) hn hn'
  have hm := reduced_mono _ _ (half_pos hu) hu (by linarith) hn (by linarith)
  have he := reduced_le_hard (rep u) hn (by linarith)
  have hd : reduced (rep u) n - reduced (rep (half u)) n ≤ 108*reduced (rep u) n/u.val := by
    have hs : (1+54/(u.val/2)) * reduced (rep (half u)) n =
        reduced (rep (half u)) n + 108*reduced (rep (half u)) n/u.val := by field_simp;ring
    have hm' : reduced (rep (half u)) n ≤ reduced (rep u) n := hm
    change reduced .hard n ≤ _ * reduced (rep (half u)) n at hc
    rw [hs] at hc
    linarith only [he,hc,div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hm' (show (0:ℝ) ≤ 108 by norm_num)) hu.le]
  have ht : reduced (rep u) n - reduced (rep (half u)) n < u.val/4 * A := by
    refine hd.trans_lt ?_
    field_simp at hA ⊢
    nlinarith only [hA]
  filter_upwards [(h₁.sub h₂).eventually_lt_const ht] with b hb
  have he := ground_slope s (half u) (n,b)
  apply lt_of_mul_lt_mul_left _ hu.le
  change value (rep u) (n,b) - value (rep (half u)) (n,b) < _ at hb
  change _ ≤ (u.val/2-u.val)/2 * _ at he
  linarith only [he,hb]

end Contact
end Moat
