module

public import Moat.JetPair
public import Moat.PrismSum

/-! # Counting centers in a thin shell at the scale of the corrected remainder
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


omit [NeZero L] in
theorem Scale.step (hs : Scale L h t r d τ δ) : t ≤ δ*t/τ := by
  rw [le_div_iff₀ hs.tau,mul_comm t]
  exact mul_le_mul_of_nonneg_right hs.angle hs.tpos.le

omit [NeZero L] in
theorem Scale.step_le (hs : Scale L h t r d τ δ) : δ*t/τ ≤ t/τ :=
  div_le_div_of_nonneg_right (mul_le_of_le_one_left hs.tpos.le
    (show δ ≤ 1 by linarith only [hs.small])) hs.tau.le

omit [NeZero L] in
theorem Scale.tL (hs : Scale L h t r d τ δ) : 1 ≤ t*L :=
  hs.mesh.trans (mul_le_mul_of_nonneg_right hs.inner (Nat.cast_nonneg _))

theorem choices (hs : Scale L h t r d τ δ) (hh : Track.Grid L H (δ*t/τ))
    (hr : R ⊆ shell L t) (hc : Cluster (Visible Y S R W P) (10^46) (t/τ)) :
    ((candidates H Y S R W P).card:ℝ) ≤ (10^58/δ)*H^2 := by
  obtain ⟨K,hK,hv⟩ := hc
  let u := δ*t/τ
  let v := t/τ
  have hu : t ≤ u := hs.step
  have huv : u ≤ v := hs.step_le
  have ht := hs.tpos
  have h₀ := ht.trans_le hu
  have h₁ := h₀.trans_le huv
  have he : candidates H Y S R W P ⊆ K.biUnion (fun k => window k (10^47*v) (65*u)) := by
    intro c hc
    obtain ⟨q,hq,ho⟩ := (mem_filter.mp hc).2
    obtain ⟨k,hk,hg⟩ := hv q hq
    have hm : height q ≤ t := (mem_filter.mp (hr hq.1)).2
    have hx : gap c q ≤ 64*u := (gap_comm c q).le.trans (hh.off ho)
    refine mem_biUnion.mpr ⟨k,hk,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩⟩
    · change height c ≤ _
      linarith only [change_g c q,hx,hm,hu]
    change gap q k ≤ 10^46*v at hg
    linarith only [gap_tri c q k,hx,hg,huv,h₁]
  have hm : 1 ≤ u*L := hs.tL.trans (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _))
  have hg : 1 ≤ v*L := hm.trans (mul_le_mul_of_nonneg_right huv (Nat.cast_nonneg _))
  refine (Nat.cast_le.mpr ((card_le_card he).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum (fun k _ => ball_shell (by positivity : 0 < 65*u) (by linarith only [hm])
    (by positivity : 0 < 10^47*v) (by linarith only [hg]) k)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hK' : (K.card:ℝ) ≤ 16 := by exact_mod_cast hK
  have hb : u ≤ 1 := huv.trans (hs.dx.trans (hs.le.trans (hs.ratio.trans hs.top)))
  have hn : min 1 u*L ≤ 8*H := hh.2.2.2
  rw [min_eq_right hb] at hn
  have hδ := hs.err
  have hx : δ*v = u := by unfold u v; ring
  rw [div_mul_eq_mul_div,le_div_iff₀ hδ]
  unfold volume
  have hm' := mul_le_mul_of_nonneg_right hK' (sq_nonneg (u*L))
  rw [show (K.card:ℝ)*(800*(10^47*v)*(65*u)*(L:ℝ)^2)*δ =
    (800*10^47*65)*(K.card*(u*L)^2) by rw [← hx]; ring]
  linarith only [hm',pow_le_pow_left₀ (by positivity) hn 2,sq_nonneg (H:ℝ)]

open Moat.Glide Moat.Prism
variable {ψ : Wave (Site L)} {M : Family L Unit (Site L)}

omit [NeZero L] in
theorem Scale.at (hs : Scale L h t r d τ δ) : δ*t ≤ t :=
  mul_le_of_le_one_left hs.tpos.le (by linarith only [hs.small])

theorem estimate (hs : Scale L h t r d τ δ) (hy : Blur τ (δ*t) Y)
    (hr : R ⊆ shell L t) (hm : Free M) (hu : ‖ψ‖ = 1)
    (hc : Anchored τ t Y S R W) (hA : 0 ≤ A)
    (hw : ∀ {H : ℕ}, Track.Grid L H (δ*t/τ) → ∀ p q, Visible Y S R W p q →
      ∀ c, Offset H c q → Control H W p c (A^2)) :
    |rect (bundle ψ M (smear Y (Track.mask W))) S R| ≤
      10^70*A*price ψ h R τ t (δ*t)*√(occ ψ S) := by
  have ht := hs.tpos
  have hτ := hs.tau
  have hδ := hs.err
  have hl := hs.tL
  have htu := hs.step
  have hL := hl.trans (mul_le_mul_of_nonneg_right htu (Nat.cast_nonneg _))
  have he' := hs.fine.trans (depth_lower hy.theta ht hy.size)
  have hd := hs.mesh.trans (mul_le_mul_of_nonneg_right he' (Nat.cast_nonneg _))
  obtain ⟨H,hg⟩ := grid (ht.trans_le htu) hL
  have hx (p q : Site L) (he : Visible Y S (reach τ t R) W p q) : Visible Y S R W p q :=
    ⟨(mem_filter.mp he.1).1,he.2⟩
  have ha (p : Site L) : Cluster (Visible Y S (reach τ t R) W p) (10^46) (t/τ) :=
    SpanPair.cluster hy.theta ht (fun q he => hc p q (hx p q he))
  have hv := volume_pos L
  have hsub : reach τ t R ⊆ shell L t := (filter_subset ..).trans hr
  have he := Track.estimate hg.pos hg.small hy.pos hm hu (reads H Y S (reach τ t R) W)
    (by positivity) (fun p => choices hs hg hsub (ha p)) (sq_nonneg A)
    (fun p c hc => by
      obtain ⟨q,hq,ho⟩ := (mem_filter.mp hc).2
      exact hw hg p q (hx p q hq) c ho)
    (Track.cover hg (hs.pos.trans_le he') (ht.trans_le htu) hd hL hy.pos
      (fun z hz q hq => ⟨(gap_le hτ hs.top (hy.minus hz q)).trans
        (le_mul_of_one_le_left (by positivity) (by norm_num)),(Prism.covered hy hs.at hz hq).2⟩))
    (hg.area ht hl htu hsub) (by positivity)
  rw [Glide.restrict hτ ht hc]
  apply le_of_sq_le_sq
  · rw [sq_abs]
    refine he.trans (le_trans ?_ (Prism.count hy ht hs.pos hs.fine A ψ S R))
    apply mul_le_mul_of_nonneg_left _ (occ_nonneg ψ S)
    have hc' : 0 ≤ Lens.amount ψ (reach τ t R) (tax (depth τ t (δ*t))) := fund_pos ..
    have hh := hs.pos.trans_le he'
    rw [show δ*t/τ = δ*(t/τ) by ring,
      show Track.total Y (δ*(t/τ)) (depth τ t (δ*t)) =
        δ*Track.total Y (t/τ) (depth τ t (δ*t)) by unfold Track.total;ring]
    have hm : 0 ≤ Track.total Y (t/τ) (depth τ t (δ*t)) := by unfold Track.total; positivity
    rw [show 2*(51200*(δ*(t/τ))*t*volume L) =
      δ*(2*(51200*(t/τ)*t*volume L)) by ring,mul_assoc δ (Track.total ..),←mul_add,
      ←mul_assoc,show 16*(10^58/δ)*A^2*δ=16*10^58*A^2 by field_simp]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by norm_num) (sq_nonneg A)) (by positivity)
  exact mul_nonneg (mul_nonneg (by positivity) (price_pos hy.theta ht hy.size)) (sqrt_nonneg _)

end Jet
end Moat
