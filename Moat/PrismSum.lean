module

public import Moat.PrismZone

/-! # Combining the commutator bound with localized geometric errors
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Prism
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
open Moat.Glide
variable {h : ℝ} {n m : ℕ} {D : Finset (Site L)}

variable {K : Square L} {c e : ℝ}


theorem step (hk : Spectral.Symmetric K) (hc : 0 ≤ c) (ht : 0 < t)
    (hv : Radial ψ K h (4*t) c e) :
    |level K (4*t) - level K t| ≤ 8*c*√(kineticOn ψ (outside L t)) + 2*e := by
  have hs := shell_mono L (by linarith : t ≤ 4*t)
  have hu : outside L t ⊆ shell L (4*t) := sdiff_subset
  have hl : EnergyLeg h (4*t) (outside L t) :=
    Or.inr (fun _ hx => by rw [mul_div_cancel_left₀ _ (by norm_num)];exact (mem_sdiff.mp hx).2)
  have he := sqrt_le_sqrt (local_tail ψ ht (S:=outside L t) (fun _ hx => (mem_sdiff.mp hx).2))
  rw [sqrt_div (kineticOn_pos ..),sqrt_sq ht.le] at he
  rw [level,level,rect_diff K hs,hk.transpose (shell L t)]
  refine (abs_add_le ..).trans
    ((add_le_add (hv _ _ hu (subset_refl _) hl) (hv _ _ hu hs hl)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left ((le_div_iff₀ ht).mp he) hc]

theorem series (ha : 0 < a) (hc : 0 ≤ c) (hk : Spectral.Symmetric K)
    {F : ℝ → ℝ} (hj : ∀ i : ℕ, i ≤ j →
      Radial ψ K h (4^i*a) c (F (4^i*a))) :
    |level K (4^j*a)-level K a| ≤ 8*c*(√j*√(kinetic ψ)) +
      2*∑ i ∈ range j, F (4^(i+1)*a) := by
  have hh : |level K (4^j*a)-level K a| ≤
      8*c*∑ i ∈ range j, √(Spectral.slice ψ a i) + 2*∑ i ∈ range j, F (4^(i+1)*a) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h₀ := hj _ (le_refl (j+1))
      have ht : 0 < 4^j*a := by positivity
      rw [pow_succ',mul_assoc] at h₀
      rw [sum_range_succ,sum_range_succ,pow_succ',mul_assoc]
      refine (abs_sub_le _ (level K (4^j*a)) _).trans ?_
      refine (add_le_add (step hk hc ht h₀) (ih (fun i hi => hj _ (Nat.le_succ_of_le hi)))).trans_eq ?_
      rw [Spectral.slice]
      ring
  exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left (slice_sum ha ψ j) (by positivity)) le_rfl)

theorem sum_inv (ha : 0 < a) (e : ℝ) (j : ℕ) :
    ∑ i ∈ range j, e/√(4^(i+1)*a) = e/√a - e/√(4^j*a) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ,ih,pow_succ',mul_assoc,Side.sqrt_next (by positivity : 0 < 4^j*a)]
    ring

theorem shell_target (hψ : State .hard N ψ) (hm : Free M) (p : Sector r τ Z f g)
    (hh : 0 < h) (hl : 1 ≤ h*L) (hha : h ≤ a) (ha : a ≤ r*τ)
    (hτ : 10^4*a ≤ τ^2) (hm' : 3 ≤ 4^m*a) :
    |level (bundle ψ M (Glide.target Z f g r τ h)) a| ≤
      8*Prism.bulk ψ h τ a*(√m*√(kinetic ψ)) +
        2*localFee ψ h τ a / √a := by
  have hx := hh.trans_le hha
  have he := bulk_pos (ψ:=ψ) (h:=h) p.pos hx
  have hs := series (j:=m) (F:=fun t => localFee ψ h τ a / √t) hx he
    (symmetric_target ψ M Z f g r τ h) (fun i _ => high_radial p hψ.unit hm hh hl hha
      (le_mul_of_one_le_left hx.le (one_le_pow₀ (by norm_num))) hτ ha)
  rw [level,shell_full L hm',kill hψ,zero_sub,abs_neg,sum_inv hx] at hs
  refine hs.trans (add_le_add le_rfl ?_)
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (sub_le_self _
    (div_nonneg (localFee_pos hh hx) (sqrt_nonneg _))) (by norm_num)

end Prism
end Moat
