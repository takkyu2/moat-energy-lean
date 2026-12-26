module

public import Moat.JetSmooth

/-! # Local smoothness of the four factors in the first-order correction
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

def vicinity (r : ℝ) (q : Site L) (v : Site L) := gap v q ≤ r

theorem smaller (P k q : Site L) : gap (P-k) (P-q) ≤ 4*gap k q := by
  have he := back_gap P (P-k) q
  rwa [sub_sub_cancel] at he

theorem num_cross (P q : Site L) :
    |numerator (P-(q+ex L+ey L)) (q+ex L+ey L) - numerator (P-(q+ex L)) (q+ex L) -
      (numerator (P-(q+ey L)) (q+ey L) - numerator (P-q) q)| ≤ 5120/L^2 := by
  rw [show numerator (P-(q+ex L+ey L)) (q+ex L+ey L) - numerator (P-(q+ex L)) (q+ex L) -
      (numerator (P-(q+ey L)) (q+ey L) - numerator (P-q) q) =
    (spin (P-(q+ex L)) (q+ex L) - spin (P-q) q) *
      (c (P-(q+ey L)).2 - c (P-q).2) by
        simp only [numerator,normal,G,spin,ex,ey,Prod.fst_sub,Prod.snd_sub,
          Prod.fst_add,Prod.snd_add,add_zero]
        ring,abs_mul]
  have hx : |spin (P-(q+ex L)) (q+ex L) - spin (P-q) q| ≤ 80/L :=
    (spin_move ..).trans (by rw [show (80:ℝ)/L=5*(16/L) by ring];linarith only [smaller P (q+ex L) q,x_step q])
  have hy : |c (P-(q+ey L)).2 - c (P-q).2| ≤ 64/L :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans
      ((le_add_of_nonneg_left (step_nonneg ..)).trans
        ((smaller P (q+ey L) q).trans (by rw [show (64:ℝ)/L=4*(16/L) by ring];linarith only [step_bound L q])))
  exact (mul_le_mul hx hy (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem num_smooth (hs : Scale L h t r d τ δ) (hc : Chart d τ t (P-q) q) :
    Smooth r (10000*r*τ) (vicinity r q) (fun v => numerator (P-v) v) := by
  have ht := hs.tau
  have hr := hs.rpos
  have hd := hs.factor.trans hs.ratio
  refine ⟨by positivity,fun v hv => (domain hc hs hv).2.trans
    (by linarith only [mul_pos hr ht]),?_,?_⟩
  · intro k l hk hl
    have hv : gap k l ≤ 2*r := by
      unfold vicinity at hk hl
      linarith only [gap_tri k q l,gap_comm l q,hk,hl]
    have he := num_move (k':=P-k) (q':=k) (domain hc hs hl).1 (by abel)
      (by linarith only [smaller P k l,hv,hd,hr]) (by linarith only [hv,hd,hr])
    refine he.trans ?_
    rw [show 10000*r*τ*gap k l/r=10000*τ*gap k l by field_simp]
    linarith only [mul_le_mul_of_nonneg_left (smaller P k l) ht.le,mul_nonneg ht.le (gap_nonneg k l)]
  intro k _
  refine (num_cross P k).trans ?_
  rw [mul_pow,←div_div]
  exact div_le_div_of_nonneg_right ((le_div_iff₀ (by positivity : 0 < r^2)).mpr
    (by nlinarith only [mul_le_mul_of_nonneg_left (hs.le.trans hs.ratio) hr.le,
      sq_nonneg r])) (sq_nonneg _)

theorem inv_smooth (hs : Scale L h t r d τ δ) (hc : Chart d τ t (P-q) q) :
    Smooth r (16/τ) (vicinity r q) (fun v => (s v.2)⁻¹) := by
  have ht := hs.tau
  have hr := hs.rpos
  have he (v : Site L) (hv : vicinity r q v) : τ/4 ≤ |s v.2| := (domain hc hs hv).1.2.2.2.2
  refine ⟨by positivity,?_,?_,?_⟩
  · intro v hv
    rw [abs_inv]
    exact (one_div_le_one_div_of_le (by positivity) (he v hv) |>.trans
      (by field_simp;norm_num : 1/(τ/4) ≤ 16/τ)) |>.trans' (one_div _).symm.le
  · intro v w hv hw
    have h₁ := he v hv
    have h₂ := he w hw
    have hn := abs_pos.mp (lt_of_lt_of_le (by positivity : 0 < τ/4) h₁)
    have hm := abs_pos.mp (lt_of_lt_of_le (by positivity : 0 < τ/4) h₂)
    rw [inv_sub_inv hn hm,abs_div,abs_mul,abs_sub_comm]
    refine (div_le_div_of_nonneg_right (sine_gap v w) (by positivity)).trans ?_
    refine (div_le_div_of_nonneg_left (gap_nonneg v w) (by positivity)
      (mul_le_mul h₁ h₂ (by positivity) (abs_nonneg _))).trans ?_
    field_simp
    linarith only [mul_le_mul_of_nonneg_left (hs.le.trans hs.ratio) (gap_nonneg v w)]
  intro v _
  simp only [ex,Prod.snd_add,add_zero,sub_self,abs_zero]
  positivity

theorem angular_smooth (hr : 0 < r) (hf : Tame r f) (hm : Tame r m) (P : Site L) :
    Smooth r 50 D (angular f m P) := by
  refine ⟨by norm_num,fun v _ => (angular_unit hf hm P v).trans (by norm_num),
    fun v w _ _ => angular_change hr hf hm P w v,?_⟩
  intro v _
  rw [x_fixed hf hm,add_right_comm,x_fixed hf hm,sub_self,abs_zero]
  positivity

theorem dy_smooth (hz : Frame r Z) (i : Site L) :
    Smooth r (10^7/r) D (fun v => dy Z (v-i)) := by
  have hr := hz.1
  refine ⟨by positivity,fun v _ => (dy_size hz _).trans
    (div_le_div_of_nonneg_right (by norm_num) hr.le),?_,?_⟩
  · intro v w _ _
    have he : gap (v-i) (w-i) ≤ 2*gap v w := by
      simpa only [sub_eq_add_neg] using gap_shift v w (-i)
    refine (dy_lip hz _ _).trans ?_
    field_simp
    linarith only [he,gap_nonneg v w]
  intro v _
  rw [show v+ex L+ey L-i=v-i+ex L+ey L by abel,show v+ex L-i=v-i+ex L by abel,
    show v+ey L-i=v-i+ey L by abel]
  refine (dy_mixed hz _).trans ?_
  rw [show (10:ℝ)^7/r/(r*L)^2=10^7/(r^3*L^2) by ring]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

omit [NeZero L] in
theorem Smooth.enlarge (hf : Smooth r A D F) (hr : 0 < r) (he : A ≤ B) :
    Smooth r B D F :=
  ⟨hf.pos.trans he,fun q h => (hf.size q h).trans he,
    fun q v h e => (hf.lip q v h e).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he (gap_nonneg ..)) hr.le),
    fun q h => (hf.cross q h).trans (div_le_div_of_nonneg_right he (sq_nonneg _))⟩

theorem term_smooth (hs : Scale L h t r d τ δ) (hw : Window r d τ Z f m)
    (hc : Chart d τ t (P-q) q) (i : Site L) :
    Smooth r (10^25) (vicinity r q) (fun v => term Z f m (P-v) v i) := by
  have hr := hs.rpos
  have ht := hs.tau
  have he := ((angular_smooth hr hw.inner hw.outer P).mul
    ((num_smooth hs hc).mul (inv_smooth hs hc) hr) hr).mul
      (dy_smooth hw.window i) hr
  simp only [term,angular,pull,div_eq_mul_inv] at he ⊢
  refine he.enlarge hr ?_
  field_simp
  norm_num

end Jet
end Moat
