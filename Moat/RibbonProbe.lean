module

public import Moat.RibbonRows

/-! # Biased and signed transverse probes in either orientation
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Ribbon
open Moat.Chords Moat.Cloud Moat.Pane Moat.Across Moat.Spectral Moat.SpanPair
open Moat.Dual Moat.Localized Moat.Aperture Moat.Prism Moat.Glide

variable {L : ℕ} [NeZero L] {k q z i l : Site L}
    {Z Y S R D : Finset (Site L)} {r d t h τ δ a b A B C : ℝ}
    {f g m : Site L → ℝ} {F J : Site L → Site L → ℝ}
    {ψ : Wave (Site L)} {M : Family L Unit (Site L)}


structure Layer (L : ℕ) (r t : ℝ) : Prop where
  pos : 0 < t
  le : t ≤ r
  small : r ≤ 1/1000
  mesh : 1 ≤ t*L

omit [NeZero L] in
theorem Layer.tiny (hl : Layer L r t) : t ≤ 1/100 := by linarith only [hl.le,hl.small]

omit [NeZero L] in
theorem Layer.rpos (hl : Layer L r t) : 0 < r := hl.pos.trans_le hl.le

omit [NeZero L] in
theorem Layer.mesh' (hl : Layer L r t) : 1 ≤ r*L :=
  hl.mesh.trans (mul_le_mul_of_nonneg_right hl.le (Nat.cast_nonneg _))

theorem phase {p : Site L → ℝ} (hp : Reproduces (32*r) l p) (hl : Layer L r t)
    (hg : ∀ q ∈ R, |g q| ≤ A) (hr : R ⊆ shell L t) (P : Site L) :
    phaseVolume (fun _ : Unit => p) (fun (_ _ : Unit) => cut R g) P ≤
      10^6*A^2*r*t*volume L := by
  have ht := hl.pos
  have h₀ := hl.rpos
  simp only [phaseVolume,Fintype.sum_unique]
  rw [←sum_subset (subset_univ (window (P-l) (1152*r) t)) (by
    intro q _ hh
    by_cases hq : q ∈ R
    · have hz : p (P-q) = 0 := by
        by_contra hn
        apply hh
        exact mem_filter.mpr ⟨hr hq,by linarith only [back_gap P q l,hp.2.2.1 _ hn]⟩
      rw [hz,zero_mul]
    simp [cut,hq])]
  refine (sum_le_sum (g:=fun _ => A^2) (fun q _ =>
    (mul_le_of_le_one_left (sq_nonneg (cut R g q)) (hp.1 (P-q)).2).trans ?_)).trans ?_
  · by_cases hq : q ∈ R
    · simpa only [cut,ite_eq_left hq,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hg q hq) 2
    simpa [cut,hq] using sq_nonneg A
  rw [sum_const,nsmul_eq_mul]
  have he := mul_le_mul_of_nonneg_right
    (window_count (P-l) ht hl.tiny (by linarith [hl.le] : t ≤ 1152*r) hl.mesh) (sq_nonneg A)
  have hv := volume_pos L
  linarith only [he,show 0 ≤ A^2*r*t*volume L by positivity]

theorem second_sq (hu : ‖ψ‖ = 1) (hm : Free M) (hl : Layer L r t)
    (hg : ∀ q ∈ R, |g q| ≤ A) (hr : R ⊆ shell L t) (hf : Short r S F) :
    (line M ψ (cut R g) (fun i => cut S (F i)))^2 ≤
      (2*(10^6*A^2*r*t*volume L) + 1024*Spectral.mass ψ (cut R g)) *
        ∑ i, Spectral.mass ψ (cut S (F i)) := by
  have ht := hl.pos
  have hh := hl.rpos
  have hv := volume_pos L
  obtain ⟨p,hp,hb⟩ := Relay.shared (L:=L) (by positivity : 0 < 32*r)
    (by linarith only [hl.small]) (by linarith only [hl.mesh'])
  refine Relay.reverse (p:=p) hm hu (fun i k => ((hp i).1 k).1)
    (fun i k hk => (hp i).2.1 k ?_) (fun i => phase (hp i) hl hg hr)
    (by positivity) (hp 0).2.2.2 hb
  by_cases he : k ∈ S
  · exact hf i k he (by simpa only [cut,ite_eq_left he] using hk)
  exact False.elim (hk (by simp [cut,he]))

theorem first_sq (hu : ‖ψ‖ = 1) (hm : Free M) (hl : Layer L r t)
    (hz : Frame r Z) (hf : Bounded Z R B F) (hs : Short r R F) (hr : R ⊆ shell L t)
    (g : Site L → ℝ) :
    (line M ψ g (fun i => cut R (F i)))^2 ≤
      Spectral.mass ψ g * (2*(10^12*B^2*r*t)*volume L + 10^8*B^2*occ ψ R) := by
  have ht := hl.pos
  have hh := hl.rpos
  have he := hm.probe_le hu (fun _ => g) _ (by positivity : 0 ≤ 10^12*B^2*r*t)
    (rows hz hf hs hr ht hl.tiny hl.le hl.mesh)
  simp only [Fintype.sum_unique] at he
  exact he.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hf.mass hz ψ))
    (mass_nonneg ..))

theorem first_le (hu : ‖ψ‖ = 1) (hm : Free M) (hl : Layer L r t)
    (hz : Frame r Z) (hf : Bounded Z R B F) (hs : Short r R F) (hr : R ⊆ shell L t)
    (hb : 0 ≤ B) (ha : 0 ≤ A) (hx : Spectral.mass ψ g ≤ A^2) :
    |line M ψ g (fun i => cut R (F i))| ≤
      10^8*B*Relay.rankFee L r t (occ ψ R)*A := by
  have ht := hl.pos
  have hh := hl.rpos
  have hv := volume_pos L
  have hn := occ_nonneg ψ R
  apply le_of_sq_le_sq _ (by unfold Relay.rankFee; positivity)
  rw [sq_abs,Relay.rankFee,mul_pow,mul_pow,mul_pow (10^8:ℝ),add_sq,
    sq_sqrt (by positivity),sq_sqrt hn]
  refine (first_sq hu hm hl hz hf hs hr g).trans
    ((mul_le_mul_of_nonneg_right hx (by positivity)).trans ?_)
  linarith only [show 0 ≤ A^2*B^2*r*t*volume L by positivity,
    show 0 ≤ A^2*B^2*occ ψ R by positivity,
    show 0 ≤ A^2*B^2*√(r*t*volume L)*√(occ ψ R) by positivity]

theorem second_le (hu : ‖ψ‖ = 1) (hm : Free M) (hl : Layer L r t)
    (hg : ∀ q ∈ R, |g q| ≤ A) (hr : R ⊆ shell L t) (hf : Short r S F)
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hx : ∑ i, Spectral.mass ψ (cut S (F i)) ≤ 10^8*B^2) :
    |line M ψ (cut R g) (fun i => cut S (F i))| ≤
      10^8*A*Relay.rankFee L r t (occ ψ R)*B := by
  have ht := hl.pos
  have hh := hl.rpos
  have hv := volume_pos L
  have hn := occ_nonneg ψ R
  apply le_of_sq_le_sq _ (by unfold Relay.rankFee; positivity)
  rw [sq_abs,Relay.rankFee,mul_pow,mul_pow,mul_pow (10^8:ℝ),add_sq,
    sq_sqrt (by positivity),sq_sqrt hn]
  refine (second_sq hu hm hl hg hr hf).trans
    ((mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Relay.cap ψ R g hg) (by norm_num))) hx
        (sum_nonneg fun _ _ => mass_nonneg ..) (by positivity)).trans ?_)
  linarith only [show 0 ≤ A^2*B^2*r*t*volume L by positivity,
    show 0 ≤ A^2*B^2*occ ψ R by positivity,
    show 0 ≤ A^2*B^2*√(r*t*volume L)*√(occ ψ R) by positivity]

theorem first (hu : ‖ψ‖ = 1) (hm : Free M) (hl : Layer L r t)
    (hz : Frame r Z) (hf : Bounded Z R B F) (hs : Short r R F) (hr : R ⊆ shell L t)
    (hb : 0 ≤ B) (ha : 0 ≤ A) (hg : ∀ q ∈ S, |g q| ≤ A) :
    |line M ψ (cut S g) (fun i => cut R (F i))| ≤
      10^8*(A*B)*Relay.rankFee L r t (occ ψ R)*√(occ ψ S) := by
  have hn := occ_nonneg ψ S
  exact (first_le hu hm hl hz hf hs hr hb (by positivity : 0 ≤ A*√(occ ψ S))
    ((Relay.cap ψ S g hg).trans_eq (by rw [mul_pow,sq_sqrt hn]))).trans_eq (by ring)

theorem second (hu : ‖ψ‖ = 1) (hm : Free M) (hl : Layer L r t)
    (hz : Frame r Z) (hf : Bounded Z S B F) (hs : Short r S F) (hr : R ⊆ shell L t)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hg : ∀ q ∈ R, |g q| ≤ A) :
    |line M ψ (cut R g) (fun i => cut S (F i))| ≤
      10^8*(A*B)*Relay.rankFee L r t (occ ψ R)*√(occ ψ S) := by
  have hn := occ_nonneg ψ S
  exact (second_le hu hm hl hg hr hs ha (by positivity : 0 ≤ B*√(occ ψ S))
    ((hf.mass hz ψ).trans_eq (by rw [mul_pow,sq_sqrt hn,mul_assoc]))).trans_eq (by ring)

end Ribbon
end Moat
