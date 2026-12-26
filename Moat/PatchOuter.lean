module

public import Moat.PatchMove
public import Moat.GlideSequence

/-! # Changing the averaging radius outside the central square, using contact cancellation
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
variable {X Y' : VectorMask L Unit J}

theorem fare_le (ha : 0 < a) (hat : a ≤ t) (he : E ≤ a) : fare t a E ≤ 2*t := by
  have ht := ha.trans_le hat
  have he' : √(t/a) * E ≤ t := by
    refine (mul_le_mul_of_nonneg_left he (sqrt_nonneg _)).trans ?_
    apply le_of_sq_le_sq _ ht.le
    rw [mul_pow,sq_sqrt (by positivity)]
    rw [sq t]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hat ht.le)
    field_simp
  rw [fare]
  linarith only [he']

omit [Fintype J] in
theorem target_value (α C a : ℝ) (F : Site L → Site L → J → ℝ) (u : Unit) (i : J) :
    target α C a F u i = lifted (part L a) (fun p => lift α C F p i) := by
  rw [lifted_smooth]
  rfl

theorem target_sym (α C a : ℝ) (F : Site L → Site L → J → ℝ)
    (M : Family L Unit J) (ψ : Wave (Site L)) :
    Spectral.Symmetric (bundle ψ M (target α C a F)) := by
  intro k q
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [target_value,lifted_sym _ _ k q,atom_comm _ _ k q]

theorem gap_sym (h₁ : Spectral.Symmetric (bundle ψ M X)) (h₂ : Spectral.Symmetric (bundle ψ M Y')) :
    Spectral.Symmetric (bundle ψ M (X-Y')) := by
  intro k q
  have he (k q : Site L) : bundle ψ M (X-Y') k q = bundle ψ M X k q - bundle ψ M Y' k q := by
    simp only [bundle,Pi.sub_apply,sub_mul,sum_sub_distrib]
  rw [he,h₁ k q,h₂ k q,he]

theorem source_sym (hw : Data α η A C d F) (M : Family L Unit J) (ψ : Wave (Site L)) :
    Spectral.Symmetric (bundle ψ M (source F)) := by
  intro k q
  simp only [bundle,source,hw.flip k q,atom_comm _ _ k q]

theorem kill (hψ : State .hard N ψ) (M : Family L Unit J)
    (α C a : ℝ) (F : Site L → Site L → J → ℝ) :
    rect (bundle ψ M (target α C a F)) univ univ = 0 := by
  rw [rect_bundle]
  simp only [target_value,lifted_kill hψ.fits,sum_const_zero]

theorem outer (hw : Data α η A C d F) (hs : ∀ k l, Sparse B (F k l))
    (hp : 0 ≤ D) (hD : weight α C B ≤ D^2)
    (hψ : State .hard N ψ) (hm : Free M) (hE : 0 ≤ E) (hn : bound N ψ h E)
    (hh : 0 < h) (hl : 1 ≤ h*L) (ha : h ≤ a) (ha' : a ≤ 1/20)
    (he : E ≤ a) (hat : a ≤ t) {m : ℕ} (hT : 3 ≤ 4^m*t) :
    |level (bundle ψ M (target α C a F - target α C h F)) t| ≤
      8 * (32*(gain α*D)*a*√(volume L)) * (√m * √(kinetic ψ)) := by
  have ha₀ := hh.trans_le ha
  have ht := ha₀.trans_le hat
  have hg := gain_pos α
  have hi (j : ℕ) (_ : j ≤ m) :
      Side.Charged (bundle ψ M (target α C a F - target α C h F)) ψ (shell L (4^j*t))
        (32*(gain α*D)*a*√(volume L)*(4^j*t)) := by
    have hj := hat.trans (le_mul_of_one_le_left ht.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n:=j)))
    refine (moves hw hs hp hD hψ hm hE hn hh hl ha ha' hj).increase ?_
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (fare_le ha₀ hj he) ha₀.le) (by positivity)) (sqrt_nonneg _))
      (le_of_eq (by ring))
  have hx := Glide.series ht (by positivity : 0 ≤ 32*(gain α*D)*a*√(volume L))
    (gap_sym (target_sym α C a F M ψ) (target_sym α C h F M ψ)) hi
  rwa [Spectral.level,shell_full L hT,rect_bundle_sub,kill hψ,kill hψ,sub_self,zero_sub,abs_neg] at hx

variable (hw : Data α η A C d F) (hs : ∀ k l, Sparse B (F k l))
    (hp : 0 ≤ D) (hD : weight α C B ≤ D^2)
    (hψ : State σ N ψ) (hm : Free M) (hE : 0 ≤ E) (hn : bound N ψ h E)
    (hh : 0 < h) (hl : 1 ≤ h*L)
include hw hs hp hD hψ hm hE hn hh hl


theorem low (hC : 0 < C)
    (hf : ∀ p i, Jet.Smooth d (C*d) (fun _ => True) (fun q => F (p-q) q i))
    (ht : h ≤ t) (hd : t ≤ d) (ht' : t ≤ 1/20) :
    Side.Charged (bundle ψ M (smear (part L t) (source F) - target α C h F))
      ψ (shell L t) (10^7 * gain α * D * t * (t+E) * √(volume L)) := by
  have ha := central hw hs hp hD hψ hm hE hn hh hl hC hf ht hd ht'
  have hb := moves hw hs hp hD hψ hm hE hn hh hl ht ht' le_rfl
  have hg := gain_pos α
  have h₀ := hh.trans_le ht
  refine (ha.gap hb).increase ?_
  rw [fare,div_self h₀.ne',sqrt_one,one_mul,←add_mul]
  apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
  linarith only [show 0 ≤ gain α * D * t * (t+E) by positivity]

end Patchwork
end Moat
