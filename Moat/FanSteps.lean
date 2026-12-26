module

public import Moat.FanCover
public import Moat.RelayWiden

/-! # Adapting both shell widths and the exchange normalization to each annulus
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Fan
open Moat.Dual Moat.Spectral Moat.Record Moat.Chords Moat.Across
open Moat.Pane Moat.Cloud Moat.SpanPair

variable {L N j m : ℕ} [NeZero L] {ψ : Wave (Site L)} {T : Tag L}
    {r d τ t h w a b : ℝ} {Z : Finset (Site L)} {k l : Site L}
    {f g : Site L → ℝ}

open Moat.Aperture

def Supported (τ : ℝ) (f : Site L → ℝ) :=
  UnitMask f ∧ ∀ k, f k ≠ 0 → |s k.2| ≤ 16*τ

omit [NeZero L] in
theorem band_support (ht : 0 < τ) : Supported τ (band (L:=L) τ) :=
  ⟨band_unit ht,fun _ hk => by linarith only [(band_active ht hk).2,ht]⟩

omit [NeZero L] in
theorem mate_support (d τ : ℝ) : Supported τ (mate (L:=L) d τ) :=
  ⟨mate_unit d τ,fun _ hk => (mate_active hk).2⟩

theorem Supported.area (hf : Supported τ f) (ht : 0 < t) (htτ : t ≤ τ) (hl : 1 ≤ t*L) :
    Spectral.area (cut (shell L t) f) ≤ 128000*τ*t*volume L := by
  have hp := ht.trans_le htτ
  have hv := volume_pos L
  have hm := hf.1.cut (S:=shell L t)
  by_cases hs : 16*τ ≤ 1/1000
  · refine le_trans (b:=Spectral.area (innerCut L (16*τ) t)) ?_ ?_
    · refine sum_le_sum fun k _ => ?_
      by_cases hk : f k = 0
      · simp only [cut,hk,ite_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
          zero_pow,sq_nonneg]
      rw [innerCut,cut,cut,show near (16*τ) k = 1 from
        shade_core (by positivity : 0 < 16*τ) (hf.2 k hk)]
      split
      · exact pow_le_pow_left₀ (hf.1 k).1 (hf.1 k).2 2
      exact le_rfl
    linarith only [inner_area (by positivity : 0 < 16*τ) hs ht (by linarith) hl,
      show 0 < τ*t*volume L by positivity]
  refine ((hm.area_bound (S:=shell L t) (by intro k hk;simp [cut,hk])).trans
    (shell_card ht.le hl)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right (le_of_not_ge hs)
    (show 0 ≤ t*volume L by positivity)]

theorem loss (ψ : Wave (Site L)) (hf : UnitMask f) (hr : 0 < r) (hrt : r ≤ t) :
    Spectral.mass ψ (cut (shell L t) f - cut (shell L r) f) ≤ kinetic ψ / r^2 := by
  rw [Relay.step_mask L f hrt]
  refine le_trans ?_ (occ_tail ψ hr (S:=shell L t \ shell L r) (fun _ h => (mem_sdiff.mp h).2))
  unfold Spectral.mass Spectral.occ
  rw [←sum_subset (subset_univ (shell L t \ shell L r)) (by intro k _ hk;simp [cut,hk])]
  refine sum_le_sum fun k hk => mul_le_of_le_one_left (sq_nonneg _) ?_
  have he := hf.cut (S:=shell L t \ shell L r) k
  exact (pow_le_pow_left₀ he.1 he.2 2).trans_eq (one_pow _)

theorem change (hψ : State .hard N ψ) (hs : Solo T) (hf : UnitMask f) (hg : Supported τ g)
    (hr : 0 < r) (hrt : r ≤ t) (hrw : r ≤ w) (hw : w ≤ 4*r)
    (ht : w ≤ τ) (hl : 1 ≤ r*L) :
    |P ψ T (cut (shell L t) f - cut (shell L r) f) (cut (shell L w) g)| ≤
      1000*toll ψ N (8*τ) r := by
  have hv := volume_pos L
  have hp := hr.trans_le (hrw.trans ht)
  refine (P_bound hψ.unit hs _ _).trans ?_
  refine le_trans ?_ (pay_toll (N:=N) (loss ψ hf hr hrt) (by positivity : 0 < 8*τ) hr)
  refine le_trans ?_ (le_mul_of_one_le_left (sqrt_nonneg _) (by norm_num : (1:ℝ) ≤ 2))
  apply sqrt_le_sqrt
  rw [mul_comm (Spectral.mass ψ _)]
  apply mul_le_mul_of_nonneg_right _ (mass_nonneg ..)
  linarith only [(hg.1.cut (S:=shell L w)).mass_le hψ,hg.area (hr.trans_le hrw) ht
    (hl.trans (mul_le_mul_of_nonneg_right hrw (Nat.cast_nonneg _))),
    mul_le_mul_of_nonneg_right hw (show 0 ≤ τ*volume L by positivity),
    Nat.cast_nonneg (α:=ℝ) N,show 0 < τ*r*volume L by positivity]

def pair (ψ : Wave (Site L)) (T : Tag L) (d τ t : ℝ) :=
  P ψ T (leg τ t) (peer d τ t)

theorem step (hψ : State .hard N ψ) (hs : Solo T) (d : ℝ)
    (hr : 0 < r) (hrt : r ≤ t) (ht : t ≤ 4*r) (htτ : t ≤ τ) (hl : 1 ≤ r*L) :
    |pair ψ T d τ t-pair ψ T d τ r| ≤ 2000*toll ψ N (8*τ) r := by
  have hf := band_support (L:=L) (hr.trans_le (hrt.trans htτ))
  have hg := mate_support (L:=L) d τ
  have hi := change hψ hs hf.1 hg hr hrt hrt ht htτ hl
  have ho := change hψ hs hg.1 hf hr hrt le_rfl (by linarith) (hrt.trans htτ) hl
  rw [P_sub] at hi ho
  rw [P_swap ψ T (cut _ (mate d τ)),P_swap ψ T (cut _ (mate d τ))] at ho
  refine (abs_sub_le _ (P ψ T (leg τ r) (peer d τ t)) _).trans ?_
  exact (add_le_add hi ho).trans_eq (by ring)

theorem variation (hψ : State .hard N ψ) (hs : Solo T) (d : ℝ)
    (hr : 0 < r) (hrt : r ≤ t) (htτ : t ≤ τ) (hl : 1 ≤ r*L) :
    |pair ψ T d τ t-pair ψ T d τ r| ≤ 4000*toll ψ N (8*τ) r := by
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (t/r) (by norm_num : (1:ℝ) < 4)
  rw [div_lt_iff₀ hr] at hj
  induction j generalizing r with
  | zero =>
    rw [pow_zero,one_mul] at hj
    exact False.elim (not_lt_of_ge hrt hj)
  | succ j ih =>
    rcases le_total t (4*r) with ht|ht
    · exact (step hψ hs d hr hrt ht htτ hl).trans (by linarith only [toll_pos ψ N (8*τ) hr])
    rw [pow_succ,mul_assoc] at hj
    have he := ih (by positivity : 0 < 4*r) ht (by linarith) hj
    have hh := step hψ hs d hr (by linarith : r ≤ 4*r) le_rfl (ht.trans htτ) hl
    refine (abs_sub_le _ (pair ψ T d τ (4*r)) _).trans ?_
    linarith only [he,hh,toll_step ψ N (8*τ) hr]

open Moat.Aperture Moat.Screen Moat.Bridge
variable {δ : ℝ} {I : Type} [Fintype I] {Q : I → Site L → ℝ}

def price (r τ a b : ℝ) := √(1/b^2 + 10^13*τ*(r*τ)/a)

theorem price_pos (hr : 0 < r) (ht : 0 < τ) (ha : 0 < a) (hb : 0 < b) :
    0 < price r τ a b := by unfold price; positivity

theorem take (hz : Admissible r Z) (ha : 0 < a) (ht : 0 < τ) (hp : 0 < r) (hr : r ≤ 1)
    (hl : 1 ≤ r*τ*L) (d b : ℝ) :
    takeCost (back Z r (peer d τ (r*τ))) a b ≤ price r τ a b := by
  have hv := volume_pos L
  apply sqrt_le_sqrt
  refine add_le_add le_rfl (div_le_div_of_nonneg_right ((div_le_iff₀ hv).mpr ?_) ha.le)
  have he : area (peer d τ (r*τ) (L:=L)) ≤ 128000*τ*(r*τ)*volume L :=
    (mate_support d τ).area (by positivity) (mul_le_of_le_one_left ht.le hr) hl
  linarith only [back_area hz (peer d τ (r*τ)),he,show 0 < τ*(r*τ)*volume L by positivity]

def slice (i : Fin m) (L : ℕ) : Site L ↪ Fin m × Site L :=
  ⟨(fun k => (i,k)), fun _ _ h => congr_arg Prod.snd h⟩

theorem line_eq (p : Parameters L N j δ d h w r a b) (hz : Admissible r Z)
    (Q : I → Site L → ℝ) (ψ : Wave (Site L)) {c : ℝ} (hc : 0 < c) (τ : ℝ) :
    pair ψ (Bridge.read Z r d h w b Q p.apos) d τ (r*τ) =
      c * Localized.line (Screen.bundle c (back Z r (peer d τ (r*τ)))
          (value Z r d h w b Q p.apos)) ψ
        (innerCut L d w) (front Z (leg τ (r*τ))) := by
  rw [pair,Bridge.read,swap_exact hz,Localized.line,mul_sum]
  exact sum_congr rfl fun i _ => Screen.P_divided hc ψ _ _ _

theorem subfamily (p : Parameters L N j δ d h w r a b) (hz : Admissible r Z)
    (i : Fin m) (hi : width d i = τ) (hl : 1 ≤ r*τ*L) :
    Free (Screen.bundle (price r τ a b) (back Z r (peer d τ (r*τ)))
      (value Z r d h w b (register Z r d m) p.apos)) := by
  subst τ
  have ht := width_pos p.toScales.pos i
  exact moves p.beta p.apos p.bounded Z r (Bridge.strip L d h w) (register Z r d m)
    (slice i L) (price_pos p.rpos ht p.apos p.beta)
    (take hz p.apos ht p.rpos (by linarith only [p.small,p.endpt]) hl d b)

def expense (ψ : Wave (Site L)) (N j : ℕ) (r τ h a b : ℝ) :=
  testNorm r r a b * (4000*toll ψ N (8*τ) (r*τ)) +
  price r τ a b *
    (10^127*Glide.speed L N j r τ*(r*h*√N+(√j+1)*√(kinetic ψ)))

theorem narrow (hψ : State .hard N ψ)
    (p : Parameters L N j δ d h r r a b) (hz : Frame r Z)
    (i : Fin m) (hi : width d i = τ) (ht : τ ≤ 1) (hr : 10^4*r ≤ τ)
    (hl : 1 ≤ (r*τ/4^j)*L) :
    |pair ψ (Bridge.read Z r d h r b (register Z r d m) p.apos) d τ (r*τ)| ≤
      price r τ a b *
        (10^127*Glide.speed L N j r τ*(r*h*√N+(√j+1)*√(kinetic ψ))) := by
  have hr' := p.rpos
  have ht' : 0 < τ := by linarith
  have hg := sector hz p.endpt (hi ▸ width_base p.toScales.pos i : 8*d ≤ τ) ht
  have hc := price_pos hr' ht' p.apos p.beta
  have h₀ : 0 < r*τ/4^j := by positivity
  have hv : 1 ≤ (4:ℝ)^j := one_le_pow₀ (by norm_num)
  have hl' := hl.trans (mul_le_mul_of_nonneg_right
    (div_le_self (by positivity) hv) (Nat.cast_nonneg _))
  have hm := subfamily p hz.admissible i hi hl'
  have ht₁ := mul_le_of_le_one_right hr'.le ht
  have ha : r*τ/4^j ≤ r*h := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [ht₁,mul_le_mul_of_nonneg_left p.stop hr'.le,hr']
  have hb : h ≤ r*τ := p.upper.trans (by
    rw [mul_comm d]
    exact mul_le_mul_of_nonneg_left (by linarith only [hg.pos,width_base p.toScales.pos i,hi])
      hr'.le)
  have he := Relay.wide hg hψ hm h₀ hl hr (by linarith only [p.small,p.endpt])
    (by field_simp : r*τ = 4^j*(r*τ/4^j))
    (p.stop.trans (mul_le_mul_of_nonneg_left hb (by positivity))) ht₁
  rw [line_eq p hz.admissible _ ψ hc,abs_mul,abs_of_pos hc]
  have hh := Glide.speed_pos L N j hr' ht'
  exact mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_right ha (sqrt_nonneg _)) le_rfl)
    (by positivity))) hc.le

theorem paid (hψ : State .hard N ψ)
    (p : Parameters L N j δ d h r r a b) (hz : Frame r Z)
    (i : Fin m) (hi : width d i = τ) (ht : τ ≤ 1) (hr : 10^4*r ≤ τ)
    (hl : 1 ≤ (r*τ/4^j)*L) :
    |pair ψ (Bridge.read Z r d h r b (register Z r d m) p.apos) d τ r| ≤
      expense ψ N j r τ h a b := by
  let T := Bridge.read Z r d h r b (register Z r d m) p.apos
  have hn := testNorm_pos r r a b
  have hp := p.rpos
  have hτ : 0 < τ := by linarith
  have hv : 1 ≤ (4:ℝ)^j := one_le_pow₀ (by norm_num)
  have h₁ := hl.trans (mul_le_mul_of_nonneg_right
    (div_le_self (by positivity) hv) (Nat.cast_nonneg _))
  have he := variation hψ ((limited p hz.admissible (register Z r d m)).solo hn) d
    (mul_pos hp hτ) (mul_le_of_le_one_right hp.le ht) (by linarith : r ≤ τ) h₁
  have he' : |pair ψ T d τ r - pair ψ T d τ (r*τ)| ≤
      testNorm r r a b * (4000*toll ψ N (8*τ) (r*τ)) := by
    simp only [pair]
    rw [Screen.P_divided hn,Screen.P_divided hn ψ _ (leg τ (r*τ)),←mul_sub,abs_mul,abs_of_pos hn]
    exact mul_le_mul_of_nonneg_left he hn.le
  refine (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub ..).trans he')).trans ?_
  exact add_le_add le_rfl (narrow hψ p hz i hi ht hr hl)

end Fan
end Moat
