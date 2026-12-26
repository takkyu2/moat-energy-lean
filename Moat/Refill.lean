module

public import Moat.Compress

/-! # Restore the missing charge in an auxiliary box at twice the density
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset
open scoped ComplexConjugate InnerProductSpace

namespace Crush
variable {L : ℕ} [NeZero L] {N d : ℕ} {n : ℝ} {u : Repulsion} {ψ : Wave (Site L)}

theorem remix {M K : ℕ} {φ : Wave (Site L)} (h : State u M ψ) (k : State u K φ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a+b = 1)
    (ht : a*M + b*K = (N : ℝ)) (hn : 0 < n) (hn' : n < 1) (hle : n ≤ density L N) :
    volume L * reduced u n ≤ a*form u ψ + b*form u φ + 100*N/L := by
  let f (j : Bool) := if j then ψ else φ
  let m (j : Bool) := if j then M else K
  let q (j : Bool) := if j then a else b
  have hf : ∀ j, State u (m j) (f j) := by intro j; cases j; exact k; exact h
  have hq : ∀ j, 0 < q j := by intro j; cases j; exact hb; exact ha
  have hs : ∑ j, q j = 1 := by simpa [Fintype.sum_bool,q] using hab
  have hc : ∑ j, q j * (m j : ℝ) = N := by simpa [Fintype.sum_bool,q,m] using ht
  have he := mix_exact hf hq hs hn hn' (by rw [hc]; exact hle)
  rw [hc,Fintype.sum_bool] at he
  change reduced u n ≤ (a*form u ψ + b*form u φ)/volume L + 100*((N : ℝ)/volume L)/L at he
  refine (mul_le_mul_of_nonneg_left he (volume_pos L).le).trans_eq ?_
  have := volume_pos L
  field_simp

/-- Upper bound on the extra cost per particle needed to restore the density.
Its infinite-volume limit at positive n is e(2n)/n. -/
def price (L N : ℕ) [NeZero L] := ground .hard L (2*N) / (N : ℝ)

theorem price_nonneg (L N : ℕ) [NeZero L] : 0 ≤ price L N :=
  div_nonneg (ground_nonneg _ _ _) (Nat.cast_nonneg _)

theorem price_le (hN : 2*N ≤ L^2) : price L N ≤ 18 := by
  by_cases hh : N = 0
  · simp [price,hh]
  rw [price,div_le_iff₀ (by positivity)]
  exact (ground_le_nine .hard L (2*N) hN).trans_eq (by push_cast;ring)

theorem refill (h : State .hard (N-d) ψ) (hd : d ≤ N)
    (hn : 0 < n) (hn' : n < 1) (hle : n ≤ density L N) (hN : 2*N ≤ L^2) :
    volume L * reduced .hard n ≤ kinetic ψ + price L N * d + 100*N/L := by
  by_cases hh : d = 0
  · subst d
    rw [Nat.sub_zero] at h
    have he := remix h h (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
      (by ring) hn hn' hle
    simpa only [Nat.cast_zero,mul_zero,add_zero,h.fits.form,show (1:ℝ)/2*kinetic ψ + 1/2*kinetic ψ = kinetic ψ by ring] using he
  obtain ⟨φ,k,hg⟩ := exists_ground .hard L (2*N) (fun _ => hN)
  have h₁ : 0 < (d:ℝ) := by positivity
  have h₂ : 0 < (N:ℝ) := h₁.trans_le (by exact_mod_cast hd)
  have he := remix h k (a := (N:ℝ)/(N+d)) (b := (d:ℝ)/(N+d)) (by positivity) (by positivity)
    (by field_simp) (by rw [Nat.cast_sub hd]; push_cast; field_simp;ring) hn hn' hle
  rw [h.fits.form,←hg] at he
  apply he.trans
  refine add_le_add (add_le_add (mul_le_of_le_one_left (kinetic_nonneg _)
    ((div_le_one (by positivity)).mpr (by linarith))) ?_) le_rfl
  rw [price,div_mul_eq_mul_div,div_mul_eq_mul_div,mul_comm (d:ℝ)]
  exact div_le_div_of_nonneg_left (mul_nonneg (ground_nonneg _ _ _) h₁.le) h₂ (by linarith)

theorem compressed (h : State u N ψ) (hn : 0 < n) (hn' : n < 1)
    (hle : n ≤ density L N) (hN : 2*N ≤ L^2) :
    volume L * reduced .hard n ≤ clean ψ + price L N * pairs ψ + 100*N/L := by
  have aux (r : Occ (Site L)) (hr : r ∈ tags ψ) :
      ‖part r ψ‖^2 * (volume L * reduced .hard n) ≤
       kinetic (part r ψ) + price L N * ((number r : ℝ)*‖part r ψ‖^2) + ‖part r ψ‖^2 * (100*N/L) := by
    have hp := part_pos hr
    have hq : State .hard (N - number r) (unitVec (part r ψ)) :=
      ⟨fun m hm => part_fixed r h.fixed m (Finsupp.support_smul hm),
        (part_hard _ _).smul _,unitVec_norm hp⟩
    have he := mul_le_mul_of_nonneg_left (refill hq (count h.fixed hr) hn hn' hle hN)
      (sq_nonneg ‖part r ψ‖)
    rw [mul_add,mul_add,← hq.fits.form .hard,unitVec_form hp,(part_hard r ψ).form] at he
    exact he.trans_eq (by ring)
  have hs := sum_le_sum aux
  rw [←sum_mul,split_norm,h.unit,one_pow,one_mul,sum_add_distrib,sum_add_distrib,
    ←mul_sum,←sum_mul,split_norm,h.unit,one_pow,one_mul] at hs
  exact hs.trans (add_le_add (add_le_add (split_kinetic ψ)
    (mul_le_mul_of_nonneg_left (lost ψ) (price_nonneg _ _))) le_rfl)

end Crush
end Moat
