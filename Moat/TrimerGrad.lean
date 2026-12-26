module

public import Moat.Trimer

/-! # Kinetic cost of the cutoff trimer without a loss in its support radius
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace HC
variable {L M K : ℕ} [NeZero L]

variable {m f : Site L → ℂ} {V : Pair (Site L)} {t a s b D P : ℝ}

def variation (m f : Site L → ℂ) (V : Pair (Site L)) (i d : Site L) :=
  let y := near f (i+d) - near f i
  rowField (m (i+d) • y) V + rowField (y * m) (fun _ => V (i+d))

def drift (m f : Site L → ℂ) (V : Pair (Site L)) (i : Site L) :=
  rowField (near f i * m) (fun _ => stencil V i) + bond m f (stencil V i)

omit [NeZero L] in
theorem pieces_stencil (hg : ∀ i, stencil m i = 0) (f : Site L → ℂ)
    (V : Pair (Site L)) (i : Site L) :
    stencil (pieces m f V) i =
      drift m f V i + (1/2 : ℂ) • (variation m f V i (ex L) + variation m f V i (-ex L) +
        variation m f V i (ey L) + variation m f V i (-ey L)) := by
  have he : stencil (pieces m f V) i =
      rowField (stencil m i • near f i) V +
      (drift m f V i + (1/2 : ℂ) • (variation m f V i (ex L) + variation m f V i (-ex L) +
        variation m f V i (ey L) + variation m f V i (-ey L))) := by
    funext j k
    simp only [pieces,stencil,drift,variation,rowField,bond,Pi.add_apply,Pi.sub_apply,
      Pi.smul_apply,smul_eq_mul,Pi.mul_apply,←sub_eq_add_neg i]
    ring
  rw [he,hg,zero_smul,show rowField 0 V = 0 by funext j; simp [rowField],zero_add]

omit [NeZero L] in
theorem trimer_stencil (m f : Site L → ℂ) (V : Pair (Site L)) (i : Site L) :
    stencil (trimer m f V) i =
      -(stencil (pieces m f V) i + tr (stencil (pieces m f V) i)) := by
  funext j k
  simp only [stencil,trimer,tr,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul]
  ring

omit [NeZero L] in
theorem neg_step {d : Site L} (h : Step d) : Step (-d) := by
  rcases h with rfl | rfl | rfl | rfl <;> simp [Step]

theorem near_gradient (hf : ∀ d, Step d → rms (delta d f) ≤ P)
    (i d : Site L) (hd : Step d) : rms (near f (i+d) - near f i) ≤ P := by
  have he : near f (i+d) - near f i = near (delta (-d) f) i := by
    funext j
    simp only [near,delta,Pi.sub_apply,show j - (i+d) = j-i + -d by abel]
  rw [he,near_rms]
  exact hf _ (neg_step hd)

theorem variation_hs (hm : ∀ i, ‖m i‖ ≤ t)
    (hv : ∀ i, rms (V i) ≤ a) (hf : ∀ d, Step d → rms (delta d f) ≤ P)
    (i d : Site L) (hd : Step d) : hsNorm (variation m f V i d) ≤ 2 * P * t * a := by
  have ht := (norm_nonneg _).trans (hm i)
  have ha := (rms_nonneg _).trans (hv i)
  have hh := near_gradient hf i d hd
  have h1 := hs_rowField (x := m (i+d) • (near f (i+d) - near f i)) ha hv
  rw [rms_smul,mul_comm ‖m _‖] at h1
  have h2 := hs_rowField (x := (near f (i+d) - near f i) * m) ha (fun _ : Site L => hv (i+d))
  refine (hs_add _ _).trans ?_
  have hb := (rms_mul (f := near f (i+d) - near f i) ht hm).trans (mul_le_mul_of_nonneg_right hh ht)
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul hh (hm (i+d)) (norm_nonneg _)
    ((rms_nonneg _).trans hh)) ha
  linarith only [h1,h2,h₁,mul_le_mul_of_nonneg_right hb ha]

theorem drift_hs (hd : size f ≤ D) (hm : ∀ i, ‖m i‖ ≤ t)
    (hb : ∀ i, rms (stencil V i) ≤ b)
    (i : Site L) : hsNorm (drift m f V i) ≤ 2 * D * t * b := by
  have ht := (norm_nonneg _).trans (hm i)
  have hb₀ := (rms_nonneg _).trans (hb i)
  have hD := (size_nonneg _).trans hd
  have h1 := hs_rowField (x := near f i * m) hb₀ (fun _ : Site L => hb i)
  have he := ((rms_le_size (near f i)).trans_eq (near_size _ _)).trans hd
  have h2 := (rms_mul (f := near f i) ht hm).trans (mul_le_mul_of_nonneg_right he ht)
  have h3 := (pair_bond (f := f) (y := stencil V i) ht hm).hs
  have h4 := mul_le_mul hd (mul_le_mul_of_nonneg_right (hb i) ht)
    (mul_nonneg (rms_nonneg _) ht) hD
  refine (hs_add _ _).trans ?_
  linarith only [h1,h3,h4,mul_le_mul_of_nonneg_right h2 hb₀]

theorem trimer_grad (hg : ∀ i, stencil m i = 0) (hm : ∀ i, ‖m i‖ ≤ t)
    (hv : ∀ i, rms (V i) ≤ a) (hb : ∀ i, rms (stencil V i) ≤ b)
    (hd : size f ≤ D) (hf : ∀ d, Step d → rms (delta d f) ≤ P)
    (i : Site L) : hsNorm (stencil (trimer m f V) i) ≤ 8 * P * t * a + 4 * D * t * b := by
  let u := variation m f V i
  have hh := variation_hs hm hv hf i
  have h4 : hsNorm (u (ex L) + u (-ex L) + u (ey L) + u (-ey L)) ≤ 8 * P * t * a := by
    refine (hs_add _ _).trans ((add_le_add ((hs_add _ _).trans (add_le_add
      ((hs_add _ _).trans (add_le_add (hh _ (.inl rfl)) (hh _ (.inr (.inl rfl)))))
      (hh _ (.inr (.inr (.inl rfl)))))) (hh _ (.inr (.inr (.inr rfl))))).trans_eq ?_)
    ring
  have h1 : hsNorm (stencil (pieces m f V) i) ≤ 4 * P * t * a + 2 * D * t * b := by
    rw [pieces_stencil hg]
    refine (hs_add _ _).trans ?_
    rw [hs_smul,norm_div,norm_one,Complex.norm_ofNat]
    dsimp only [u] at h4
    linarith only [h4,drift_hs hd hm hb i]
  rw [trimer_stencil,←neg_one_smul ℂ,hs_smul,norm_neg,norm_one,one_mul]
  exact (hs_add _ _).trans ((add_le_add h1 ((hs_tr _).trans_le h1)).trans_eq (by ring))

theorem trimer_kinetic (hg : ∀ i, stencil m i = 0) (hm : ∀ i, ‖m i‖ ≤ t)
    (ho : ∀ i, ∑ j, conj (V i j) * m j = 0)
    (hv : ∀ i, rms (V i) ≤ a) (hs : ∀ i, size (V i) ≤ s)
    (hb : ∀ i, rms (stencil V i) ≤ b)
    (hd : size f ≤ D) (hf : ∀ d, Step d → rms (delta d f) ≤ P)
    (i : Site L) : PairBounds m (stencil (trimer m f V) i)
      (8*P*t*a + 4*D*t*b) (18*t^2*D*a) (18*t*D*s) := by
  have h := PairBounds.stencil_le (trimer_bounds hd hm ho hv hs) i
  exact ⟨trimer_grad hg hm hv hb hd hf i,h.row.trans_eq (by ring),
    h.col.trans_eq (by ring),h.sum.trans_eq (by ring)⟩

end HC
end Moat
