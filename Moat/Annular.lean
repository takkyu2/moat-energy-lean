module

public import Moat.Rect

/-! # A uniform comparison between arbitrary radial cutoffs
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Spectral
open Moat.Dual

variable {L : ℕ} [NeZero L] {I J : Type} [Fintype I] [Fintype J]

variable {K : Square L} {S T R : Finset (Site L)}
    {ψ : Wave (Site L)} {N : ℕ} {A s t : ℝ}

def cost (ψ : Wave (Site L)) (s : ℝ) := √(volume L * kinetic ψ / s)
def base (L N : ℕ) (s : ℝ) := √(N * (s*volume L))
def level (K : Square L) (s : ℝ) := rect K (shell L s) (shell L s)

theorem pay_shell (hs : 0 < s) (hL : 1 ≤ s * L) (hn : (N : ℝ) ≤ s * volume L)
    (hS : ∀ k ∈ S, k ∉ shell L s) (hT : T ⊆ shell L (4*s)) :
    pay ψ N S T ≤ 9*cost ψ s := by
  have hV := volume_pos L
  have hh := kinetic_nonneg ψ
  have ht := (Nat.cast_le.mpr (card_le_card hT) : (T.card:ℝ) ≤ _).trans
    (shell_card (by positivity) (by linarith : 1 ≤ 4*s*L))
  have hu : 2 * T.card + (N:ℝ) ≤ 81*s*volume L := by linarith [mul_pos hs hV]
  refine (pay_le ψ N S T (occ_tail ψ hs hS) hu).trans_eq ?_
  unfold cost
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [sq_sqrt (by positivity),mul_pow,sq_sqrt (by positivity)]
  field_simp
  ring

theorem pay_base {u : Repulsion} (h : State u N ψ) (hs : 0 < s)
    (hL : 1 ≤ s * L) (hn : (N : ℝ) ≤ s * volume L) :
    pay ψ N (shell L s) (shell L s) ≤ 5*base L N s := by
  have hV := volume_pos L
  have hu : 2 * ((shell L s).card:ℝ) + N ≤ 25*s*volume L := by
    linarith [shell_card hs.le hL,mul_pos hs hV]
  refine (pay_le ψ N _ _ (occ_le h _) hu).trans_eq ?_
  unfold base
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [sq_sqrt (by positivity),mul_pow,sq_sqrt (by positivity)]
  ring

theorem pay_far (hs : 0 < s) (hn : (N : ℝ) ≤ volume L) (hS : ∀ k ∈ S, k ∉ shell L s)
    (T : Finset (Site L)) :
    pay ψ N S T ≤ 2 * √(volume L * kinetic ψ) / s := by
  have hV := volume_pos L
  have ht : (T.card:ℝ) ≤ volume L := by
    have h := T.card_le_univ
    rw [card_site] at h
    unfold volume
    exact_mod_cast h
  have hh := kinetic_nonneg ψ
  have hu : 2 * T.card + (N:ℝ) ≤ 4*volume L := by linarith
  refine (pay_le ψ N S T (occ_tail ψ hs hS) hu).trans_eq ?_
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [sq_sqrt (by positivity),div_pow,mul_pow,sq_sqrt (by positivity)]
  ring

theorem Priced.far (h : Priced K ψ N univ A) (hk : Symmetric K) (ha : 0 ≤ A)
    (hs : 0 < s) (hn : (N : ℝ) ≤ volume L) (hz : rect K univ univ = 0) :
    |level K s| ≤ 4*A*√(volume L * kinetic ψ)/s := by
  have he := h.change hk (subset_univ (shell L s)) (subset_refl _)
  rw [hz,zero_sub,abs_neg] at he
  have hf (T : Finset (Site L)) :=
    mul_le_mul_of_nonneg_left (pay_far (ψ := ψ) (S := univ \ shell L s) hs hn
      (fun _ hk => (mem_sdiff.mp hk).2) T) ha
  exact he.trans ((add_le_add (hf _) (hf _)).trans_eq (by ring))

theorem Priced.step (h : Priced K ψ N R A) (hk : Symmetric K) (ha : 0 ≤ A)
    (hs : 0 < s) (hL : 1 ≤ s * L) (hn : (N : ℝ) ≤ s * volume L)
    (ht : s ≤ t) (ht' : t ≤ 4*s) (hr : shell L t ⊆ R) :
    |level K t - level K s| ≤ 18*A*cost ψ s := by
  have he := h.change hk (shell_mono L ht) hr
  have hf {T : Finset (Site L)} (hh : T ⊆ shell L (4*s)) :=
    mul_le_mul_of_nonneg_left (pay_shell (ψ := ψ) (S := shell L t \ shell L s) hs hL hn
      (fun _ hk => (mem_sdiff.mp hk).2) hh) ha
  exact he.trans ((add_le_add (hf (shell_mono L ht')) (hf (shell_mono L (ht.trans ht')))).trans_eq
    (by ring))

theorem Priced.telescope (h : Priced K ψ N R A) (hk : Symmetric K) (ha : 0 ≤ A)
    (hs : 0 < s) (hL : 1 ≤ s * L) (hn : (N : ℝ) ≤ s * volume L)
    (ht : s ≤ t) (hr : shell L t ⊆ R) :
    |level K t - level K s| ≤ 36*A*cost ψ s := by
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (t/s) (by norm_num : (1:ℝ) < 4)
  rw [div_lt_iff₀ hs] at hj
  induction j generalizing s with
  | zero =>
    rw [pow_zero,one_mul] at hj
    exact False.elim (not_lt_of_ge ht hj)
  | succ j ih =>
    rcases le_total t (4*s) with hh | hh
    · exact (h.step hk ha hs hL hn ht hh hr).trans (by
        have hx : 0 ≤ cost ψ s := sqrt_nonneg _
        linarith [mul_nonneg ha hx])
    rw [pow_succ,mul_assoc] at hj
    have he := ih (by positivity : 0 < 4*s) (by linarith)
      (by linarith [mul_pos hs (volume_pos L)]) hh hj
    have hstep := h.step hk ha hs hL hn (by linarith : s ≤ 4*s) le_rfl
      ((shell_mono L hh).trans hr)
    have hc : cost ψ (4*s) = cost ψ s / 2 := by
      rw [cost,cost,show volume L * kinetic ψ / (4*s) = (volume L * kinetic ψ / s) / 2^2 by ring,
        Real.sqrt_div' _ (by norm_num), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hc] at he
    exact (abs_sub_le _ (level K (4*s)) _).trans ((add_le_add he hstep).trans_eq (by ring))

theorem Priced.near (h : Priced K ψ N R A) (hk : Symmetric K) (ha : 0 ≤ A)
    {u : Repulsion} (hψ : State u N ψ) (hs : 0 < s)
    (hL : 1 ≤ s * L) (hn : (N : ℝ) ≤ s * volume L)
    (ht : s ≤ t) (hr : shell L t ⊆ R) :
    |level K t| ≤ A * (36*cost ψ s + 5*base L N s) := by
  have he := (shell_mono L ht).trans hr
  have hh := (h _ _ he he).trans (mul_le_mul_of_nonneg_left (pay_base hψ hs hL hn) ha)
  have hx : |level K t| - |level K s| ≤ 36*A*cost ψ s :=
    (abs_sub_abs_le_abs_sub _ _).trans (h.telescope hk ha hs hL hn ht hr)
  unfold level at *
  linarith only [hh,hx]

end Spectral
end Moat
