module

public import Moat.PatchVisible

/-! # Cost of a localized two-leg error at any positive averaging width
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Patchwork
open Moat.Chords Moat.Shear Moat.Fringe
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}
variable {F : Site L → Site L → J → ℝ} {i : J}
open Moat.Track
variable {H : ℕ} {Z S R : Finset (Site L)}
open Moat.Spectral Moat.Dual Moat.Localized
variable {Y : Finset (Site L)} {U : Site L → J → ℝ}
    {W : Site L → Site L → J → ℝ} {a b D : ℝ}
variable {N : ℕ} {σ : Repulsion} {ψ : Wave (Site L)}
    {M : Family L Unit J} {h E G : ℝ}
open Moat.Cloud

def fare (t a E : ℝ) := t + √(t/a)*E

def gain (α : ℝ) := 10^14*Fringe.factor α

theorem gain_pos (α : ℝ) : 0 < gain α :=
  mul_pos (by norm_num) (zero_lt_one.trans_le (factor_min α))

theorem support_bound (ha : 0 < a) (ha' : a ≤ 1/20) (z : Site L)
    (hz : z ∈ part L a) : gap z 0 ≤ a :=
  (mem_filter.mp ((part_bound ha ha').2 hz)).2

theorem part_pos (L : ℕ) [NeZero L] (ha : 0 < a) (ha' : a ≤ 1/20) :
    0 < ((part L a).card:ℝ) := by
  have := volume_pos L
  exact lt_of_lt_of_le (by positivity) (part_bound ha ha').1

theorem overhead (ha : 0 < a) (ha' : a ≤ 1/20) (ht : 0 < t) (hE : 0 ≤ E)
    (hn : (N:ℝ) + kinetic ψ / (2*a)^2 ≤ E^2*volume L)
    (R : Finset (Site L)) (hψ : State σ N ψ) :
    t*t*volume L+t*(2*a)*volume L/(part L a).card*(occ ψ R+kinetic ψ/(2*a)^2) ≤
      2048 * fare t a E ^ 2 * volume L := by
  have hv := volume_pos L
  have hz := part_pos L ha ha'
  have hm : t*(2*a)*volume L/(part L a).card ≤ 2048*(t/a) := by
    rw [div_le_iff₀ hz]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (part_bound ha ha').1 (by positivity))
    field_simp
    ring
  have hk := kinetic_nonneg ψ
  have hR := occ_nonneg ψ R
  refine (add_le_add le_rfl (mul_le_mul hm ((add_le_add (occ_le hψ R) le_rfl).trans hn)
    (by positivity) (by positivity))).trans ?_
  rw [fare,add_sq,mul_pow (√(t/a)),sq_sqrt (by positivity : 0 ≤ t/a)]
  linarith only [show 0 ≤ t^2*volume L by positivity,
    show 0 ≤ t*√(t/a)*E*volume L by positivity]

theorem cost_le (hα : 0 < α) (ha : 0 < a) (ha' : a ≤ 1/20) (hat : a ≤ t) (hL : 1 ≤ a*L)
    (hE : 0 ≤ E) (hn : (N:ℝ) + kinetic ψ / (2*a)^2 ≤ E^2*volume L)
    (hψ : State σ N ψ) (hm : Free M)
    (hS : S ⊆ shell L t) (hR : R ⊆ shell L t)
    (hw : ∀ p q i, radius (p-q) q ≤ 4*t → W p q i ≠ 0 → Origin α (8*t) p)
    (hG : 0 ≤ G)
    (hc : ∀ {H : ℕ}, Track.Grid L H t → ∀ p q, radius (p-q) q ≤ 4*t →
      ∀ c, Offset H c q → Control H W p c (G^2)) :
    |rect (bundle ψ M (smear (part L a) (Track.mask W))) S R| ≤
      gain α * G * fare t a E * √(volume L) * √(occ ψ S) := by
  have ht := ha.trans_le hat
  have hl := hL.trans (mul_le_mul_of_nonneg_right hat (Nat.cast_nonneg _))
  obtain ⟨H,hh⟩ := grid ht hl
  have hz := part_pos L ha ha'
  have hx (z : Site L) (hz : z ∈ part L a) (q : Site L) (_ : q ∈ R) :
      gap (q-z) q ≤ 64*t ∧ height (q-z) ≤ height q+2*a := by
    constructor <;> linarith only [Cloud.gap_back q z,support_bound ha ha' z hz,hat,ha,change_g (q-z) q]
  have hY (z : Site L) (hz : z ∈ part L a) : gap z 0 ≤ t := (support_bound ha ha' z hz).trans hat
  have hs (k : Site L) (hk : k ∈ S) : height k ≤ t := mem_shell.mp (hS hk)
  have hr (q : Site L) (hq : q ∈ R) : height q ≤ t := mem_shell.mp (hR hq)
  have he := charge_bound hh ht hl le_rfl hR hz hm hψ.unit
    (by linarith only [factor_min α] : 1 ≤ 8*Fringe.factor α) (by positivity : 0 < 2*a)
    (by linarith only [hL]) (localized hα ht hY hs hr hw) (sq_nonneg G)
    (fun p q hv => hc hh p q (close hY hs hr hv)) hx
  have hv := volume_pos L
  have ho := occ_nonneg ψ S
  have hf : 0 ≤ fare t a E := by rw [fare]; positivity
  have hg := gain_pos α
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,sq_sqrt ho,mul_pow,sq_sqrt hv.le]
  refine he.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (overhead ha ha' ht hE hn R hψ) (by positivity)) ho).trans ?_)
  rw [gain]
  linarith only [show 0 ≤ Fringe.factor α ^ 2 * G^2 * fare t a E ^ 2 * volume L * occ ψ S by positivity]

end Patchwork
end Moat
