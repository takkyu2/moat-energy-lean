module

public import Moat.GlideBand

/-! # Summing rectangular estimates against the disjoint energy slices
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Glide
open Moat.SpanPair
open Moat.Chords Moat.Cloud Moat.Across Moat.Aperture Moat.Spectral
variable {L : ℕ} [NeZero L] {k l q v z : Site L}
    {Z Y : Finset (Site L)} {r d t A B : ℝ} {f g : Site L → ℝ}


open Moat.Track
variable {H : ℕ} {u : ℝ} {P i : Site L} {x y : Ix H}

open Moat.Opposite
variable {k' l' : Site L} {τ w a b : ℝ}


open Moat.Pane
variable {Q : Site L}

open Moat.Dual Moat.Localized
variable {S R X : Finset (Site L)} {N j : ℕ} {ψ : Wave (Site L)}
  {M : Family L Unit (Site L)} {rep : Repulsion}
  {W : Site L → Site L → Site L → ℝ} {U : Site L → Site L → ℝ}

variable {h w : ℝ} {m : ℕ}


variable {K : Square L}

theorem series (hh : 0 < h) (hA : 0 ≤ A) (hk : Spectral.Symmetric K)
    (hj : ∀ i : ℕ, i ≤ j → Side.Charged K ψ (shell L (4^i*h)) (A*(4^i*h))) :
    |level K (4^j*h)-level K h| ≤ 8*A*(√j*√(kinetic ψ)) := by
  have hh' : |level K (4^j*h)-level K h| ≤ 8*A*∑ i ∈ range j, √(Spectral.slice ψ h i) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hc := hj _ (le_refl (j+1))
      have ht : 0 < 4^j*h := by positivity
      rw [pow_succ',mul_assoc] at hc
      have he := local_step hc hk (by positivity) ht
      rw [sum_range_succ,mul_add,pow_succ',mul_assoc]
      refine (abs_sub_le _ (level K (4^j*h)) _).trans ?_
      rw [add_comm (8*A*_)]
      refine add_le_add (he.trans_eq ?_) (ih (fun i hi => hj _ (Nat.le_succ_of_le hi)))
      rw [Spectral.slice]
      field_simp
      ring
  exact hh'.trans (mul_le_mul_of_nonneg_left (slice_sum hh ψ j) (by positivity))

theorem below (hψ : State rep N ψ) (hh : 0 < h) (hA : 0 ≤ A) (hk : Spectral.Symmetric K)
    (hj : ∀ i : ℕ, i ≤ j → Side.Charged K ψ (shell L (4^i*h)) (A*(4^i*h))) :
    |level K (4^j*h)| ≤ A*h*√N + 8*A*(√j*√(kinetic ψ)) := by
  have he := hj 0 (Nat.zero_le _)
  simp only [pow_zero,one_mul] at he
  have hm : |level K h| ≤ A*h*√N :=
    (he _ _ (subset_refl _) (subset_refl _)).trans
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (occ_le hψ _)) (by positivity))
  exact (sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub ..).trans (series hh hA hk hj))).trans
    (add_le_add hm le_rfl)

theorem target_value (Z : Finset (Site L)) (f g : Site L → ℝ) (r τ h : ℝ)
    (u : Unit) (i : Site L) :
    target Z f g r τ h u i =
    lifted (tiles L τ h) (fun P => liftAt Z f g r τ P i) := by
  rw [lifted_smooth]
  rfl

theorem symmetric_target (ψ : Wave (Site L)) (M : Family L Unit (Site L))
    (Z : Finset (Site L)) (f g : Site L → ℝ) (r τ h : ℝ) :
    Spectral.Symmetric (bundle ψ M (target Z f g r τ h)) := by
  intro k q
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [target_value,lifted_sym _ _ k q,atom_comm _ _ k q]

theorem symmetric_error (ψ : Wave (Site L)) (M : Family L Unit (Site L))
    (Z : Finset (Site L)) (f g : Site L → ℝ) (r τ h : ℝ) :
    Spectral.Symmetric (bundle ψ M (source Z f g-target Z f g r τ h)) := by
  intro k q
  simp only [bundle,Fintype.sum_unique,Pi.sub_apply,target_value]
  exact sum_congr rfl fun _ _ => by
    rw [source_value,source_value,lifted_sym _ _ k q,atom_comm _ _ k q,Pane.pair_flip Z f g k q]

theorem kill (hψ : State .hard N ψ) (M : Family L Unit (Site L))
    (Z : Finset (Site L)) (f g : Site L → ℝ) (r τ h : ℝ) :
    rect (bundle ψ M (target Z f g r τ h)) univ univ = 0 := by
  rw [rect_bundle]
  simp only [target_value,lifted_kill hψ.fits,sum_const_zero]

theorem shell_target (hψ : State .hard N ψ) (hm : Free M) (p : Sector r τ Z f g)
    (hh : 0 < h) (hl : 1 ≤ a*L) (hha : h ≤ a) (ha : a ≤ r*τ) (ha' : r*τ ≤ 4*a)
    (ht' : 10^4*a ≤ τ^2) (hj : a ≤ 4^j*h) (hm' : 3 ≤ 4^m*a) :
    |level (bundle ψ M (target Z f g r τ h)) a| ≤
      8*(10^109*speed L N j r τ)*(√m*√(kinetic ψ)) := by
  have he := speed_pos L N j p.window.1 p.pos
  have hx : 0 < a := hh.trans_le hha
  have hv : ∀ i : ℕ, i ≤ m → Side.Charged (bundle ψ M (target Z f g r τ h))
      ψ (shell L (4^i*a)) (10^109*speed L N j r τ*(4^i*a)) := by
    intro i _
    have hw : a ≤ 4^i*a := le_mul_of_one_le_left hx.le (one_le_pow₀ (by norm_num))
    rw [mul_right_comm]
    exact high p hψ hm hh (hl.trans (mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg _)))
      hha hw ha ha' ht' hj
  have hs := series hx (by positivity : 0 ≤ 10^109*speed L N j r τ)
    (symmetric_target ψ M Z f g r τ h) hv
  rwa [level,shell_full L hm',kill hψ,zero_sub,abs_neg] at hs

end Glide
end Moat
