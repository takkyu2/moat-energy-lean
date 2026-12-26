module

public import Moat.PatchTrim

/-! # One thin cell in the outer transverse shells
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Trellis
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
variable {X Y' : VectorMask L Unit J} {u τ T K ρ : ℝ} {j m n : ℕ}


open Moat.Patchwork

def fee (a b E : ℝ) := √(b/a) + E/a

theorem fee_nonneg (ha : 0 < a) (he : 0 ≤ E) (b : ℝ) : 0 ≤ fee a b E := by
  unfold fee
  positivity

theorem overhead (ha : 0 < a) (ha' : a ≤ 1/20) (hat : a ≤ t) (hb : 0 < b)
    (hE : 0 ≤ E) (hn : (N:ℝ) + kinetic ψ / (2*a)^2 ≤ E^2*volume L)
    (R : Finset (Site L)) (hψ : State σ N ψ) :
    t*b*volume L+t*(2*a)*volume L/(part L a).card*(occ ψ R+kinetic ψ/(2*a)^2) ≤
      2048 * (fee a b E * t)^2 * volume L := by
  have ht := ha.trans_le hat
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
  have hu : 1 ≤ t/a := (one_le_div ha).mpr hat
  have ha₁ := le_mul_of_one_le_right (by positivity : 0 ≤ t*b*volume L) hu
  have ha₂ := le_mul_of_one_le_right (by positivity : 0 ≤ 2048*(t/a)*(E^2*volume L)) hu
  rw [fee,mul_pow,add_sq,sq_sqrt (by positivity)]
  have h₃ : 0 ≤ t*b*volume L*(t/a) := by positivity
  have h₄ : 0 ≤ √(b/a)*(E/a)*t^2*volume L := by positivity
  simp only [div_eq_mul_inv] at ha₁ ha₂ h₃ h₄ ⊢
  linarith only [ha₁,ha₂,h₃,h₄]

theorem thin (hw : Data α η A C d F) (ha : h ≤ a) (ha' : a ≤ 1/20)
    (hh : 0 < h) (hl : 1 ≤ h*L) (hat : a ≤ t) (hb : 0 < b) (hbt : b ≤ t) (hbl : 1 ≤ b*L)
    (hψ : State σ N ψ) (hm : Free M) (hE : 0 ≤ E) (hn : bound N ψ h E) (hA : 0 ≤ A)
    (hS : S ⊆ shell L t) (hR : R ⊆ shell L b) :
    |rect (bundle ψ M (target α C a F)) S R| ≤
      gain α * √(A*π) * (fee a b E * t) * √(volume L) * √(occ ψ S) := by
  have ha₀ := hh.trans_le ha
  have ht := ha₀.trans_le hat
  have haL := hl.trans (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _))
  have hz := Patchwork.part_pos L ha₀ ha'
  have hx (z : Site L) (hz : z ∈ part L a) (q : Site L) (_ : q ∈ R) :
      gap (q-z) q ≤ 64*t ∧ height (q-z) ≤ height q+2*a := by
    constructor <;> linarith only [Cloud.gap_back q z,support_bound ha₀ ha' z hz,hat,ha₀,change_g (q-z) q]
  have hY (z : Site L) (hz : z ∈ part L a) : gap z 0 ≤ t := (support_bound ha₀ ha' z hz).trans hat
  have hs (k : Site L) (hk : k ∈ S) : height k ≤ t := mem_shell.mp (hS hk)
  have hr (q : Site L) (hq : q ∈ R) : height q ≤ t := (mem_shell.mp (hR hq)).trans hbt
  have he := Track.multiplier (u:=t) (S:=S) hb hbl hbt hR hz hm hψ.unit
    (by linarith only [factor_min α] : 1 ≤ 8*Fringe.factor α) (by positivity : 0 < 2*a)
    (by linarith only [haL]) (lift α C F)
    (localized hw.transverse ht hY hs hr (fun _ _ i hr hi =>
      origin_shift hw (fun hn => hi (congrFun hn i)) (by rw [gap_zero];positivity) hr))
    (by positivity : 0 ≤ A*π) (hw.bound hA) hx
  have hv := volume_pos L
  have ho := occ_nonneg ψ S
  have hf := fee_nonneg ha₀ hE b
  have hg := gain_pos α
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,sq_sqrt ho,mul_pow,sq_sqrt hv.le,mul_pow,mul_pow,sq_sqrt (by positivity)]
  refine he.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (overhead ha₀ ha' hat hb hE (hn.mono hh ha) R hψ) (by positivity)) ho).trans ?_)
  rw [gain]
  linarith only [show 0 ≤ Fringe.factor α ^ 2 * (A*π) * (fee a b E*t)^2 * volume L * occ ψ S by positivity]

end Trellis
end Moat
