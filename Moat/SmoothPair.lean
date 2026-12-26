module

public import Moat.ShiftBox
public import Moat.Average
public import Moat.Annular

/-! # Total momentum reconstruction for an arbitrary bounded pair test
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
variable {ψ : Wave (Site L)} {N : ℕ} {M : Tag L} {Z : Finset (Site L)}
    {δ d σ u v t s : ℝ}

def gateChange (Z : Finset (Site L)) (σ d u v : ℝ) :=
  smooth Z (fun k l => gate σ d u k - gate σ d u l) (fun _ q => gate σ d v q)
def defect (Z : Finset (Site L)) (σ d u v : ℝ) (U : Site L → ℝ) :=
  smooth Z (fun _ _ => 1) (fun l q => pair σ d u v l q - U (l+q))

omit [NeZero L] in
theorem decomposition (hz : 0 < (Z.card:ℝ)) (σ d u v : ℝ) (U : Site L → ℝ)
    (k q : Site L) :
    pair σ d u v k q - lifted Z U k q =
      (gateChange Z σ d u v k q + gateChange Z σ d v u k q)/2 + defect Z σ d u v U k q := by
  have he : ∀ z, pair σ d u v k q - U (k+q+z) =
      ((gate σ d u k - gate σ d u (k+z)) * gate σ d v q +
      (gate σ d v k - gate σ d v (k+z)) * gate σ d u q)/2 +
      1 * (pair σ d u v (k+z) q - U (k+z+q)) := by
    intro z
    rw [add_right_comm k q z]
    unfold pair
    ring
  have hh := sum_congr (s₁ := Z) rfl (fun z _ => he z)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,sum_add_distrib,←sum_div,sum_add_distrib] at hh
  simp only [one_mul] at hh
  unfold lifted avg gateChange defect smooth
  field_simp
  linarith only [hh]

theorem pushed (hz : ∀ z ∈ Z, Tiny t z) :
    ∀ k ∈ shell L t, ∀ z ∈ Z, k+z ∈ shell L (3*t) :=
  fun _ hk _ h => mem_shell.mpr (Thin.shift (mem_shell.mp hk) (hz _ h))

theorem change_bound (h : State .hard N ψ) (hm : Solo M)
    (hδ : 0 < δ) (hd : 0 < d) (hσ : σ^2 = 1) (hu : Center δ d u) (v : ℝ)
    (ht : 0 < t) (ht' : t < δ) (hz : 0 < (Z.card:ℝ)) (hx : ∀ z ∈ Z, Tiny t z) :
    Priced (paired ψ M (gateChange Z σ d u v)) ψ N (shell L t)
      (√(((shell L (3*t)).card:ℝ)/Z.card)*(4*t/d)) := by
  unfold gateChange
  simpa only [mul_one] using smooth_bound h hm hz (show 0 ≤ 4*t/d by positivity) zero_le_one
    (fun k l => gate σ d u k - gate σ d u l) (fun _ q => gate σ d v q) (pushed hx)
    (fun k _ z h => gate_step k hδ hd hσ hu (hx z h) ht') (fun _ _ _ _ => gate_bound ..)

theorem defect_bound (h : State .hard N ψ) (hm : Solo M)
    (hδ : 0 < δ) (hd : 0 < d) (ht : 0 < t)
    (hz : 0 < (Z.card:ℝ)) (hx : ∀ z ∈ Z, Tiny t z)
    {U : Site L → ℝ} (he : ∀ k q, Thin (3*t) k → Thin (3*t) q →
      |pair σ d u v k q - U (k+q)| ≤ 1500*(3*t)/(δ^5*d^2)) :
    Priced (paired ψ M (defect Z σ d u v U)) ψ N (shell L t)
      (√(((shell L (3*t)).card:ℝ)/Z.card)*(1500*(3*t)/(δ^5*d^2))) := by
  unfold defect
  simpa only [mul_one] using smooth_bound h hm hz zero_le_one
    (show 0 ≤ 1500*(3*t)/(δ^5*d^2) by positivity)
    (fun _ _ => 1) (fun l q => pair σ d u v l q - U (l+q)) (pushed hx)
    (fun _ _ _ _ => by norm_num) (fun l hl q hq =>
      he l q (mem_shell.mp hl) ((mem_shell.mp hq).trans (by linarith)))

omit [NeZero L] in
theorem loss_bound {A : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hd : 0 < d) (hd' : d ≤ 1) (ht : 0 < t) (ha : 0 ≤ A) (ha' : A ≤ 40/√t) :
    (A*(4*t/d)+A*(4*t/d))/2 + A*(1500*(3*t)/(δ^5*d^2)) ≤
      200000*√t/(δ^5*d^2) := by
  have hf : δ^5*d ≤ 1 := (mul_le_of_le_one_right (by positivity) hd').trans
    (pow_le_one₀ hδ.le hδ')
  have hg : (4*t/d) ≤ 4*t/(δ^5*d^2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by linarith only [mul_le_mul_of_nonneg_right hf hd.le])
  have hh : (A*(4*t/d)+A*(4*t/d))/2 + A*(1500*(3*t)/(δ^5*d^2)) ≤
      A * (5000*t/(δ^5*d^2)) := by
    have hz : 0 ≤ A*(t/(δ^5*d^2)) := by positivity
    have hc := mul_le_mul_of_nonneg_left hg ha
    simp only [div_eq_mul_inv] at hc hz ⊢
    linarith only [hc,hz]
  refine hh.trans ((mul_le_mul_of_nonneg_right ha' (by positivity)).trans_eq ?_)
  field_simp
  rw [sq_sqrt ht.le]
  ring

def defectPrice (t δ d : ℝ) := 200000*√t/(δ^5*d^2)

theorem pair_price (h : State .hard N ψ) (hm : Solo M)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hd : 0 < d) (hd' : d ≤ 1)
    (hσ : σ^2 = 1) (ht : 0 < t) (ht' : 100*(3*t) ≤ δ^7)
    (hu : Center δ d u) (hv : Center δ d v) (hz : 0 < (Z.card:ℝ))
    (hx : ∀ z ∈ Z, Tiny t z) (ha : √(((shell L (3*t)).card:ℝ)/Z.card) ≤ 40/√t)
    {U : Site L → ℝ} (he : ∀ k q, Thin (3*t) k → Thin (3*t) q →
      |pair σ d u v k q - U (k+q)| ≤ 1500*(3*t)/(δ^5*d^2)) :
    Priced (paired ψ M (fun k q => pair σ d u v k q - lifted Z U k q)) ψ N (shell L t)
      (defectPrice t δ d) := by
  have hh : t < δ := by linarith [(small_errors hδ hδ' (by positivity) ht').1]
  exact (add_three (change_bound h hm hδ hd hσ hu v ht hh hz hx)
    (change_bound h hm hδ hd hσ hv u ht hh hz hx)
    (defect_bound h hm hδ hd ht hz hx he)
    (fun k _ q _ => decomposition hz σ d u v U k q)).increase
      (loss_bound hδ hδ' hd hd' ht (by positivity) ha)

omit [NeZero L] in
theorem pair_sym (σ d u v : ℝ) : Symmetric (L := L) (pair σ d u v) := by
  intro k q
  unfold pair
  ring

theorem symmetric_rect (ψ : Wave (Site L)) (M : Tag L) (σ d u v : ℝ) (S : Finset (Site L)) :
    rect (paired ψ M (pair σ d u v)) S S =
      rect (paired ψ M (rank (gate σ d u) (gate σ d v))) S S := by
  have he : (∑ k ∈ S, ∑ q ∈ S, gate σ d u q * gate σ d v k * atom ψ M k q) =
      ∑ k ∈ S, ∑ q ∈ S, gate σ d u k * gate σ d v q * atom ψ M k q := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [atom_comm]
  simp only [rect,paired,pair,rank,div_mul_eq_mul_div,add_mul,←sum_div,sum_add_distrib]
  rw [he];ring

def pairCost (ψ : Wave (Site L)) (N : ℕ) (s t δ d : ℝ) :=
  defectPrice t δ d * (36*cost ψ s + 5*base L N s) +
    32*√(volume L * kinetic ψ)/t^2

theorem window_response (h : State .hard N ψ) (hm : Solo M)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hd : 0 < d) (hd' : d ≤ 1)
    (hσ : σ^2 = 1) (hu : Center δ d u) (hv : Center δ d v)
    (hs : 0 < s) (hL : 1 ≤ s * L) (hn : (N : ℝ) ≤ s * volume L)
    (hst : s ≤ t) (ht' : 100*(3*t) ≤ δ^7) :
    |bill (atom ψ M) (rank (cut (shell L t) (gate σ d u))
      (cut (shell L t) (gate σ d v)))| ≤ pairCost ψ N s t δ d := by
  have ht : 0 < t := hs.trans_le hst
  have ht₁ : t ≤ 1 := by linarith [(small_errors hδ hδ' (by positivity) ht').1]
  obtain ⟨Z,hz,hx,hfar,hnear⟩ := shift_box ht ht₁
    (hL.trans (mul_le_mul_of_nonneg_right hst (Nat.cast_nonneg _)))
  obtain ⟨U,hu₁,he⟩ := multiplier L hδ hδ' hd hd' hσ (by positivity) ht' hu hv
  have hh : (N:ℝ) ≤ volume L := hn.trans (mul_le_of_le_one_left (volume_pos _).le (hst.trans ht₁))
  have hf := ((lifted_bound h hm hz hu₁).increase hfar).far
    (paired_sym (lifted_sym Z U) ψ M) (by positivity) ht hh (lifted_kill h.fits M Z U)
  have hp := pair_price h hm hδ hδ' hd hd' hσ ht ht' hu hv hz hx hnear he
  have hsym : Symmetric (fun k q => pair σ d u v k q - lifted Z U k q) :=
    fun k q => congrArg₂ (· - ·) (pair_sym σ d u v k q) (lifted_sym Z U k q)
  have hc := hp.near (paired_sym hsym ψ M) (by unfold defectPrice;positivity)
    h hs hL hn hst (subset_refl _)
  unfold level at hf hc
  rw [paired_sub,symmetric_rect] at hc
  rw [←rect_bill]
  change |rect (paired ψ M (rank (gate σ d u) (gate σ d v))) (shell L t) (shell L t)| ≤ _
  have hw := abs_sub_abs_le_abs_sub
    (rect (paired ψ M (rank (gate σ d u) (gate σ d v))) (shell L t) (shell L t))
    (rect (paired ψ M (lifted Z U)) (shell L t) (shell L t))
  refine (sub_le_iff_le_add.mp (hw.trans hc)).trans ((add_le_add le_rfl hf).trans_eq ?_)
  unfold pairCost
  ring

end Spectral
end Moat
