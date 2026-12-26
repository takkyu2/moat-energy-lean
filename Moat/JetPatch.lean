module

public import Moat.JetFactors

/-! # Uniform control in an entire cell around each detected pair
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

omit [NeZero L] in
theorem Smooth.add (hf : Smooth r A D F) (hg : Smooth r B D J) :
    Smooth r (A+B) D (fun q => F q+J q) := by
  refine ⟨add_nonneg hf.pos hg.pos,fun q hq => (abs_add_le ..).trans
    (add_le_add (hf.size _ hq) (hg.size _ hq)),?_,?_⟩
  · intro k q h g
    rw [add_sub_add_comm,add_mul,add_div]
    exact (abs_add_le ..).trans (add_le_add (hf.lip k q h g) (hg.lip k q h g))
  intro q h
  rw [add_sub_add_comm,add_sub_add_comm (F (q+ey L)),add_sub_add_comm,add_div]
  exact (abs_add_le ..).trans (add_le_add (hf.cross q h) (hg.cross q h))

omit [NeZero L] in
theorem Smooth.congr (hf : Smooth r A D F) (he : ∀ q, D q → F q = J q) :
    Smooth r A D J := by
  refine ⟨hf.pos,fun q h => he q h ▸ hf.size _ h,?_,?_⟩
  · intro k q hk hq
    rw [←he k hk,←he q hq]
    exact hf.lip _ _ hk hq
  intro q h
  rw [←he _ h.both,←he _ h.horiz,←he _ h.vert,←he _ h.start]
  exact hf.cross q h

theorem packet_smooth (hw : Window r d τ Z f m) (P i : Site L) :
    Smooth r 200000 D (beam Z f m P i) := by
  refine ⟨by norm_num,?_,?_,fun q _ => (beam_regular hw.window hw.inner hw.outer P i).2.2 q⟩
  · intro q _
    rw [beam,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (angular_unit hw.inner hw.outer P q)).trans
      ((Pane.limits _ _).trans (by norm_num))
  intro k q _ _
  exact (beam_lip hw.window hw.inner hw.outer P i q k).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (gap_nonneg ..))
      hw.window.1.le)

theorem datum_smooth (hw : Window r d τ Z f m) (P i : Site L) :
    Smooth r 1000000 D (fun v => datumAt Z f m i (P-v) v) := by
  have he := (packet_smooth (D:=fun _ => True) hw P i).flip hw.window.1 P
  simp only [datumAt,sub_add_cancel,raw]
  exact ((packet_smooth hw P i).add (he.restrict (fun _ _ => trivial))).enlarge
    hw.window.1 (by norm_num)

theorem directed (hs : Scale L h t r d τ δ) (hw : Window r d τ Z f m)
    (hc : Chart d τ t (P-q) q) (i : Site L) :
    Smooth r (10^26) (vicinity r q) (fun v => patched Z f m (P-v) v i) := by
  refine (((datum_smooth hw P i).add (term_smooth hs hw hc i)).enlarge hs.rpos
    (by norm_num : (1000000:ℝ)+10^25 ≤ 10^26)).congr ?_
  intro v hv
  have hm : m (P-v) = 0 := by
    by_contra hn
    have he := abs_le.mp ((abs_abs_sub_abs_le ..).trans
      ((sine_gap (P-v) (P-q)).trans (smaller P v q)))
    have hd : d ≤ τ/100 := by
      linarith only [hs.side,mul_le_mul_of_nonneg_right hs.small hs.tau.le,hs.tau]
    unfold vicinity at hv
    linarith only [he.2,hd,(hw.other _ hn).1,hc.2.2.1,hv,hs.le,hs.tau]
  simp only [patched,term,hm,mul_zero,zero_mul,add_zero]

theorem patch_smooth (hs : Scale L h t r d τ δ) (hw : Window r d τ Z f m)
    (hc : Faces d τ t (P-q) q) (i : Site L) :
    Smooth r (10^27) (vicinity (r/4) q) (fun v => patched Z f m (P-v) v i) := by
  rcases hc with hc|hc
  · refine ((directed hs hw hc i).restrict ?_).enlarge hs.rpos (by norm_num)
    exact fun v hv => le_trans hv (by linarith only [hs.rpos] : r/4 ≤ r)
  have he : Chart d τ t (P-(P-q)) (P-q) := by rwa [sub_sub_cancel]
  have hh := (directed hs hw he i).flip hs.rpos P
  refine ((hh.restrict ?_).enlarge hs.rpos (by norm_num : 4*(10:ℝ)^26 ≤ 10^27)).congr ?_
  · intro v hv
    unfold vicinity at *
    linarith only [smaller P v q,hv]
  intro v _
  rw [sub_sub_cancel,patched_flip]

end Jet
end Moat
