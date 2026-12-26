module

public import Moat.LadderExchange

/-! # The admissible widths for simultaneous angular and radial summation
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Ladder
open Moat.Chords Moat.Cloud Moat.Pane Moat.Across Moat.Spectral Moat.SpanPair
open Moat.Dual Moat.Localized Moat.Aperture Moat.Prism Moat.Record Moat.Fan

variable {L N j n : ℕ} [NeZero L] {k q z i l : Site L}
    {Z Y S R D : Finset (Site L)} {r d t h τ δ a b w u v A B C : ℝ}
    {f g : Site L → ℝ} {F : Site L → Site L → ℝ}
    {ψ : Wave (Site L)} {M : Family L Unit (Site L)} {T : Tag L}

open Moat.Screen Moat.Bridge
variable {m : ℕ} {H : ℝ} {I : Type} [Fintype I] {Q : I → Site L → ℝ}


structure Geometry (L j : ℕ) (H r d w : ℝ) : Prop where
  pos : 0 < H
  mesh : 1 ≤ H*L
  stop : 3 ≤ 4^j*H
  low : H ≤ r*d
  factor : 10^50*r ≤ d
  square : r ≤ d^2
  wpos : 0 < w
  span : w ≤ r
  compat : r^2*d ≤ w^2

omit [NeZero L] in
theorem Geometry.rpos (e : Geometry L j H r d w) : 0 < r := e.wpos.trans_le e.span
omit [NeZero L] in
theorem Geometry.dpos (e : Geometry L j H r d w) : 0 < d := by
  linarith only [e.rpos,e.factor]

omit [NeZero L] in
theorem Geometry.lowest (e : Geometry L j H r d w) (hd : d ≤ τ) : r*d ≤ selected r w τ := by
  have hw := e.wpos
  have hr := e.rpos
  have hp := e.dpos
  have ht := hp.trans_le hd
  refine le_min (mul_le_mul_of_nonneg_left hd hr.le) ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,sq_sqrt ht.le]
  linarith only [mul_le_mul_of_nonneg_right e.compat hp.le,
    mul_le_mul_of_nonneg_left hd (sq_nonneg w)]

omit [NeZero L] in
theorem Geometry.enough (e : Geometry L j H r d w) (hd : d ≤ τ) :
    r*w ≤ τ*selected r w τ := by
  have hp := e.dpos
  have hr := e.rpos
  refine (mul_le_mul_of_nonneg_left (e.span.trans e.square) hr.le).trans ?_
  exact (le_of_eq (show r*d^2=d*(r*d) by ring)).trans
    (mul_le_mul hd (e.lowest hd) (by positivity) (hp.trans_le hd).le)

omit [NeZero L] in
theorem Geometry.slice (e : Geometry L j H r d w) (hd : d ≤ τ) (ht : τ ≤ 1) :
    Spoke.Slice L H (r*τ) r d τ :=
  ⟨e.pos,e.mesh,e.low.trans (mul_le_mul_of_nonneg_left hd e.rpos.le),le_rfl,e.factor,
    hd,ht,e.dpos.trans_le hd⟩

theorem selected_small (hw : 0 < w) (ht : τ ≤ 1) (r : ℝ) : selected r w τ ≤ w :=
  (min_le_right ..).trans
    (mul_le_of_le_one_right hw.le ((sqrt_le_sqrt ht).trans_eq sqrt_one))

def cost (ψ : Wave (Site L)) (N j : ℕ) (H r d w a b τ : ℝ) :=
  let t := selected r w τ
  testNorm r w a b * (8000*fee L τ (H*count ψ H τ) (count ψ H τ) t) +
  rate τ t a b * (10^159*Spoke.budget ψ N j H r d τ +
    22000*fee L r (H*√N) (count ψ H τ) t)

theorem paid (hψ : State .hard N ψ)
    (p : Parameters L N n δ d h w r a b) (hz : Frame r Z)
    (e : Geometry L j H r d w) (he : kinetic ψ ≤ H^2*N)
    (i : Fin m) (hi : width d i = τ) (ht : τ ≤ 1) :
    |Fan.pair ψ (Bridge.read Z r d h w b (record Z r w d m) p.apos) d τ w| ≤
      cost ψ N j H r d w a b τ := by
  let t := selected r w τ
  let T := Bridge.read Z r d h w b (record Z r w d m) p.apos
  have hd : 8*d ≤ τ := (width_base e.dpos i).trans_eq hi
  have hd' : d ≤ τ := by linarith only [hd,e.dpos]
  have hτ := e.dpos.trans_le hd'
  have hH : H ≤ t := e.low.trans (e.lowest hd')
  have ht' := e.pos.trans_le hH
  have h₁ : t ≤ w := selected_small e.wpos ht r
  have h₂ := (e.span.trans p.endpt).trans hd'
  have hl := e.mesh.trans (mul_le_mul_of_nonneg_right hH (Nat.cast_nonneg _))
  have hn := testNorm_pos r w a b
  have hc := Ladder.rate_pos hτ ht' p.apos p.beta
  have hf := variation hψ.unit ((limited p hz.admissible (record Z r w d m)).solo hn)
    d e.pos ht' h₁ h₂ hl
  have hx : |Fan.pair ψ T d τ w - Fan.pair ψ T d τ t| ≤
      testNorm r w a b * (8000*fee L τ (H*count ψ H τ) (count ψ H τ) t) := by
    simp only [Fan.pair]
    rw [Screen.P_divided hn,Screen.P_divided hn ψ _ (Fan.leg τ t),←mul_sub,abs_mul,abs_of_pos hn]
    exact mul_le_mul_of_nonneg_left hf hn.le
  refine (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub ..).trans hx)).trans
    (add_le_add le_rfl ?_)
  have hm := subfamily p hz.admissible i hi rfl ht' (h₁.trans h₂) hl
  unfold T
  rw [Ladder.line_eq p hz.admissible _ ψ hc,abs_mul,abs_of_pos hc]
  exact mul_le_mul_of_nonneg_left (Ladder.transverse hψ hm hz (e.slice hd' ht)
    he e.stop hd e.square hH (min_le_left ..) h₁) hc.le

end Ladder
end Moat
