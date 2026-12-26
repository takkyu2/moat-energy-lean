module

public import Moat.JetMotion

/-! # A local product rule for amplitudes, Lipschitz bounds and mixed increments
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Jet
open Moat.Chords Moat.SpanPair Moat.Cloud Moat.Pane Moat.Across Moat.Spectral

variable {L : ℕ} [NeZero L] {k q p l z i : Site L} {x y w : ZMod L}
    {u v ρ τ t r d h A B : ℝ} {Z : Finset (Site L)}
    {f m : Site L → ℝ}

variable {δ : ℝ}


open Moat.Track Moat.Localized Moat.Dual Moat.Aperture
variable {H : ℕ} {Y S R : Finset (Site L)} {P : Site L}
    {W : Site L → Site L → Site L → ℝ}


variable {D E : Site L → Prop} {F J : Site L → ℝ} {q' : Site L}

structure Corners (D : Site L → Prop) (q : Site L) : Prop where
  start : D q
  horiz : D (q+ex L)
  vert : D (q+ey L)
  both : D (q+ex L+ey L)

structure Smooth (r A : ℝ) (D : Site L → Prop) (F : Site L → ℝ) : Prop where
  pos : 0 ≤ A
  size : ∀ q, D q → |F q| ≤ A
  lip : ∀ q q', D q → D q' → |F q-F q'| ≤ A*gap q q'/r
  cross : ∀ q, Corners D q →
    |F (q+ex L+ey L)-F (q+ex L) - (F (q+ey L)-F q)| ≤ A/(r*L)^2

omit [NeZero L] in
theorem Smooth.restrict (hf : Smooth r A D F) (he : ∀ q, E q → D q) :
    Smooth r A E F :=
  ⟨hf.pos,fun q h => hf.size q (he q h),fun q k h g => hf.lip q k (he q h) (he k g),
    fun q h => hf.cross q ⟨he _ h.start,he _ h.horiz,he _ h.vert,he _ h.both⟩⟩

theorem Smooth.flip (hf : Smooth r A D F) (hr : 0 < r) (P : Site L) :
    Smooth r (4*A) (fun q => D (P-q)) (fun q => F (P-q)) := by
  have h := hf.pos
  refine ⟨by positivity,fun q hq => (hf.size _ hq).trans (by linarith only [h]),?_,?_⟩
  · intro q l hq hl
    have he := back_gap P (P-q) l
    rw [sub_sub_cancel] at he
    exact (hf.lip _ _ hq hl).trans (div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left he h).trans_eq (by ring)) hr.le)
  intro q hc
  have hx : P-(q+ex L+ey L)+ex L = P-(q+ey L) := by abel
  have hy : P-(q+ex L+ey L)+ey L = P-(q+ex L) := by abel
  have hb : P-(q+ey L)+ey L = P-q := by abel
  have he := hf.cross (P-(q+ex L+ey L))
    ⟨hc.both,by rw [hx];exact hc.vert,by rw [hy];exact hc.horiz,by rw [hx,hb];exact hc.start⟩
  rw [hx,hy,hb] at he
  refine le_trans (le_of_eq ?_) (he.trans (div_le_div_of_nonneg_right
    (by linarith only [h]) (sq_nonneg _)))
  congr 1; ring

theorem x_step (q : Site L) : gap (q+ex L) q ≤ 16/L := by
  simpa only [gap,ex,ey,Prod.fst_add,Prod.snd_add,add_zero,stepDist,sub_self,abs_zero,
    add_zero,zero_add] using step_bound L (q.2,q.1)

omit [NeZero L] in
theorem Smooth.first (hf : Smooth r A D F) (hr : 0 < r)
    (hk : D k) (hq : D q) (h : gap k q ≤ 16/L) :
    |F k-F q| ≤ 16*A/(r*L) :=
  (hf.lip _ _ hk hq).trans ((div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h hf.pos) hr.le).trans_eq (by ring))

theorem Smooth.mul (hf : Smooth r A D F) (hg : Smooth r B D J) (hr : 0 < r) :
    Smooth r (1024*A*B) D (fun q => F q*J q) := by
  have ha := hf.pos
  have hb := hg.pos
  refine ⟨by positivity,?_,?_,?_⟩
  · intro q hq
    rw [abs_mul]
    exact (mul_le_mul (hf.size q hq) (hg.size q hq) (abs_nonneg _) ha).trans
      (by linarith only [mul_nonneg ha hb])
  · intro k q hk hq
    refine (abs_sub_le _ (F q*J k) _).trans ?_
    rw [←sub_mul,←mul_sub,abs_mul,abs_mul]
    refine (add_le_add (mul_le_mul (hf.lip k q hk hq) (hg.size k hk) (abs_nonneg _)
      (div_nonneg (mul_nonneg ha (gap_nonneg ..)) hr.le))
      (mul_le_mul (hf.size q hq) (hg.lip k q hk hq) (abs_nonneg _) ha)).trans ?_
    field_simp
    linarith only [mul_nonneg (mul_nonneg ha hb) (gap_nonneg k q)]
  intro q hc
  have hm : gap (q+ex L+ey L) (q+ey L) ≤ 16/L :=
    by rw [add_right_comm];exact x_step _
  rw [show F (q+ex L+ey L)*J (q+ex L+ey L)-F (q+ex L)*J (q+ex L) -
      (F (q+ey L)*J (q+ey L)-F q*J q) =
    (F (q+ex L+ey L)-F (q+ex L) - (F (q+ey L)-F q))*J (q+ex L+ey L) +
    (F (q+ex L)-F q)*(J (q+ex L+ey L)-J (q+ex L)) +
    (F (q+ey L)-F q)*(J (q+ex L+ey L)-J (q+ey L)) +
    F q*(J (q+ex L+ey L)-J (q+ex L)-(J (q+ey L)-J q)) by ring]
  refine (abs_add_le ..).trans ((add_le_add ((abs_add_le ..).trans
    (add_le_add (abs_add_le ..) le_rfl)) le_rfl).trans ?_)
  simp only [abs_mul]
  have h₀ := mul_le_mul (hf.cross q hc) (hg.size _ hc.both) (abs_nonneg _) (by positivity)
  have h₁ := mul_le_mul (hf.first hr hc.horiz hc.start (x_step _))
    (hg.first hr hc.both hc.horiz (step_bound ..)) (abs_nonneg _) (by positivity)
  have h₂ := mul_le_mul (hf.first hr hc.vert hc.start (step_bound ..))
    (hg.first hr hc.both hc.vert hm) (abs_nonneg _) (by positivity)
  have h₃ := mul_le_mul (hf.size _ hc.start) (hg.cross q hc) (abs_nonneg _) ha
  refine (add_le_add (add_le_add (add_le_add h₀ h₁) h₂) h₃).trans ?_
  rw [show A/(r*L)^2*B + 16*A/(r*L)*(16*B/(r*L)) +
    16*A/(r*L)*(16*B/(r*L)) + A*(B/(r*L)^2) =
    (514*A*B)/(r*L)^2 by ring]
  exact div_le_div_of_nonneg_right (by linarith only [mul_nonneg ha hb]) (sq_nonneg _)

end Jet
end Moat
