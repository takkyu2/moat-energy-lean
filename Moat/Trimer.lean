module

public import Moat.PairBounds
public import Moat.Kernel

/-! # A symmetric three-site correction with a logarithmic cutoff
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace HC
variable {L M K : ℕ} [NeZero L]

def near (f : Site L → ℂ) (i j : Site L) := f (j-i)

/-- Three of the six terms. The other three are obtained by transposition. -/
def pieces (m f : Site L → ℂ) (V : Pair (Site L)) (i : Site L) : Pair (Site L) :=
  rowField (m i • near f i) V +
    rowField (near f i * m) (fun _ => V i) +
    bond m f (V i)

def trimer (m f : Site L → ℂ) (V : Pair (Site L)) (i : Site L) : Pair (Site L) :=
  -(pieces m f V i + tr (pieces m f V i))

variable {m f : Site L → ℂ} {V : Pair (Site L)} {t a s b D P : ℝ}

omit [NeZero L] in
theorem trimer_symm (m f : Site L → ℂ) (V : Pair (Site L)) (i j k : Site L) :
    trimer m f V i j k = trimer m f V i k j := by
  simp only [trimer,tr,Pi.neg_apply,Pi.add_apply,add_comm]

omit [NeZero L] in
theorem trimer_swap (hf : ∀ x, f (-x) = f x) (h : ∀ i j, V i j = V j i)
    (m : Site L → ℂ) (i j : Site L) : trimer m f V i j = trimer m f V j i := by
  funext k
  have he (x y : Site L) : f (x-y) = f (y-x) := by rw [←neg_sub y x,hf]
  simp only [trimer,tr,pieces,rowField,near,bond,Pi.neg_apply,Pi.add_apply,Pi.mul_apply,
    Pi.smul_apply,smul_eq_mul,he i j,he i k,he j k,h i j,h i k,h j k]
  ring

omit [NeZero L] in
theorem trimer_diag (hf : f 0 = 1) (he : ∀ x, f (-x) = f x)
    (h : ∀ i j, V i j = V j i) (m : Site L → ℂ) (i k : Site L) :
    trimer m f V i i k + 2*m i * V i k =
      -2 * f (k-i) * (m i * V i k + m k * V i i) := by
  simp only [trimer,tr,pieces,rowField,near,bond,Pi.neg_apply,Pi.add_apply,Pi.mul_apply,
    Pi.smul_apply,smul_eq_mul,sub_self,hf,h k i,show f (i-k) = f (k-i) by rw [←neg_sub k i,he]]
  ring

theorem near_size (f : Site L → ℂ) (i : Site L) : size (near f i) = size f :=
  size_equiv f (Equiv.subRight i)

theorem near_rms (f : Site L → ℂ) (i : Site L) : rms (near f i) = rms f :=
  rms_equiv f (Equiv.subRight i)

theorem rms_le_size {X : Type} [Fintype X] (f : X → ℂ) : rms f ≤ size f :=
  sqrt_le_iff.mpr ⟨size_nonneg f,sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _⟩

theorem diagonal_error (hf : f 0 = 1) (he : ∀ x, f (-x) = f x)
    (h : ∀ i j, V i j = V j i) (hd : size f ≤ D)
    (hm : ∀ i, ‖m i‖ ≤ t) (hv : ∀ i j, ‖V i j‖ ≤ 2*t^2) (i : Site L) :
    size (trimer m f V i i + (2*m i) • V i) ≤ 8*t^3*D := by
  have ht := (norm_nonneg _).trans (hm i)
  have hw (j k l : Site L) : ‖m j * V k l‖ ≤ t * (2*t^2) := by
    rw [norm_mul]; exact mul_le_mul (hm _) (hv _ _) (norm_nonneg _) ht
  calc
    _ ≤ ∑ k, ‖near f i k‖ * (8*t^3) := by
      refine sum_le_sum fun k _ => ?_
      rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,trimer_diag hf he h,norm_mul,norm_mul,
          norm_neg,Complex.norm_ofNat,near]
      refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
        (add_le_add (hw _ _ _) (hw _ _ _))) (by positivity)).trans_eq ?_
      ring
    _ ≤ _ := by
      rw [←sum_mul,←size,near_size,mul_comm]
      exact mul_le_mul_of_nonneg_left hd (by positivity)

theorem trimer_bounds (hd : size f ≤ D)
    (hm : ∀ i, ‖m i‖ ≤ t) (ho : ∀ i, ∑ j, conj (V i j) * m j = 0)
    (hv : ∀ i, rms (V i) ≤ a) (hs : ∀ i, size (V i) ≤ s) (i : Site L) :
    PairBounds m (trimer m f V i) (6*t*D*a) (6*t^2*D*a) (6*t*D*s) := by
  have ht := (norm_nonneg _).trans (hm i)
  have ha := (rms_nonneg _).trans (hv i)
  have hs₀ := (size_nonneg _).trans (hs i)
  have hD := (size_nonneg _).trans hd
  have h1 : size (m i • near f i) ≤ t*D := by
    rw [size_smul,near_size]
    exact mul_le_mul (hm _) hd (size_nonneg _) ht
  have h2 : size (near f i * m) ≤ t*D := by
    rw [mul_comm t]
    exact (size_mul' hm).trans (mul_le_mul_of_nonneg_right ((near_size _ _).trans_le hd) ht)
  have hx (x : Site L → ℂ) (h : size x ≤ t*D) (W : Pair (Site L))
      (hw : ∀ j, ∑ k, conj (W j k) * m k = 0)
      (ha' : ∀ j, rms (W j) ≤ a) (hs' : ∀ j, size (W j) ≤ s) :
      PairBounds m (rowField x W) (t*D*a) (t*D*(t*a)) (t*D*s) :=
    (pair_rowField ht ha hm hw ha' hs').mono
      (mul_le_mul_of_nonneg_right ((rms_le_size _).trans h) ha)
      (mul_le_mul_of_nonneg_right h (by positivity))
      (mul_le_mul_of_nonneg_right h hs₀)
  have hy : PairBounds m (bond m f (V i)) (t*D*a) (t*D*(t*a)) (t*D*s) := by
    refine (pair_bond ht hm).mono ?_ ?_ ?_
    · refine (mul_le_mul hd (mul_le_mul_of_nonneg_right (hv i) ht)
        (mul_nonneg (rms_nonneg _) ht) hD).trans_eq ?_
      ring
    · refine (mul_le_mul hd (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hv i) ht) ht)
        (mul_nonneg (mul_nonneg (rms_nonneg _) ht) ht) hD).trans_eq ?_
      ring
    · refine (mul_le_mul hd (mul_le_mul_of_nonneg_right (hs i) ht)
        (mul_nonneg (size_nonneg _) ht) hD).trans_eq ?_
      ring
  have hp := (((hx _ h1 V ho hv hs).add
    (hx _ h2 (fun _ => V i) (fun _ => ho i) (fun _ => hv i) (fun _ => hs i))).add hy).symmNeg
  exact hp.mono (by linarith) (by linarith) (by linarith)

theorem PairBounds.stencil_le {A : Site L → Pair (Site L)} {H C S : ℝ}
    (h : ∀ i, PairBounds m (A i) H C S) (i : Site L) :
    PairBounds m (stencil A i) (3*H) (3*C) (3*S) := by
  have hh := (((((h (i+ex L)).add (h (i-ex L))).add (h (i+ey L))).add
    (h (i-ey L))).smul (1/2 : ℂ)).add (h i).neg
  rw [norm_div,norm_one,Complex.norm_ofNat] at hh
  rw [stencil,sub_eq_add_neg]
  exact hh.mono (by ring_nf; exact le_rfl) (by ring_nf; exact le_rfl) (by ring_nf; exact le_rfl)

end HC
end Moat
