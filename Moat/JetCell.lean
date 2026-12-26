module

public import Moat.JetPatch
public import Moat.JetGrid

/-! # Discrete cell estimates for the corrected multiplier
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
theorem Scale.buffer (hs : Scale L h t r d τ δ) : 1024*(δ*t/τ) ≤ r := by
  rw [mul_div_assoc δ]
  have he := mul_le_mul_of_nonneg_left hs.dx hs.err.le
  linarith only [he,mul_le_mul_of_nonneg_right hs.small hs.rpos.le,hs.rpos]

theorem corners (hh : Track.Grid L H u) (hL : 1 ≤ u*L) (hu : 1024*u ≤ r)
    (ho : Offset H k q) (a b : ℕ) (ha : a < H) (hb : b < H) :
    Corners (vicinity (r/4) q) (k+((a:ZMod L),(b:ZMod L))) := by
  let v := k+((a:ZMod L),(b:ZMod L))
  have hv : Offset H k v := by
    unfold Offset v
    rw [add_sub_cancel_left]
    exact ⟨(ZMod.val_natCast_of_lt (ha.trans_le hh.small)).trans_lt ha,
      (ZMod.val_natCast_of_lt (hb.trans_le hh.small)).trans_lt hb⟩
  have hl : 0 < (L:ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hp : 16/(L:ℝ) ≤ 16*u := (div_le_iff₀ hl).mpr (by linarith only [hL])
  have he : gap v q ≤ 128*u := by
    linarith only [hh.off ho,hh.off hv,gap_comm q k,gap_tri v k q]
  have hx : gap (v+ex L) q ≤ 144*u := by
    linarith only [he,gap_tri (v+ex L) v q,(x_step v).trans hp]
  have hy : gap (v+ey L) q ≤ 144*u := by
    linarith only [he,gap_tri (v+ey L) v q,(step_bound L v).trans hp]
  have hw : gap (v+ex L+ey L) q ≤ 160*u := by
    linarith only [hx,gap_tri (v+ex L+ey L) (v+ex L) q,(step_bound L (v+ex L)).trans hp]
  change Corners (vicinity (r/4) q) v
  constructor <;> unfold vicinity <;> linarith only [he,hx,hy,hw,hu,gap_nonneg v q]

theorem cell {x y : Ix H} (hh : Track.Grid L H u) (hr : 0 < r) (hu : 0 < u)
    (hur : u ≤ r) (hf : Smooth r (10^27) D F)
    (hc : ∀ a b : ℕ, a < H → b < H → Corners D (k+((a:ZMod L),(b:ZMod L))))
    (hx : x.2 = true ∨ y.2 = true) :
    |Track.diff k x y F| ≤ 10^30*u/r := by
  have hH := hh.2.2.1
  have hL : 0 < (L:ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have ha : (H:ℝ)*(16*10^27/(r*L)) ≤ 10^30*u/r := by
    field_simp
    linarith only [hH,show 0 < u*L by positivity]
  rcases x with ⟨a,_|_⟩ <;> rcases y with ⟨b,_|_⟩
  · simp at hx
  · let q := k+((0:ZMod L),(b.val:ZMod L))
    have he : k+((0:ZMod L),(b.val:ZMod L)+1) = q+ey L := by simp [q,ey,add_assoc]
    simp only [Track.diff,Track.delta,Bool.false_eq_true,ite_false,ite_true,Nat.cast_zero,
      Nat.cast_add,Nat.cast_one,he,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) H)]
    have hv : Corners D q := by simpa only [Nat.cast_zero] using hc 0 b.val hh.pos b.isLt
    exact (mul_le_mul_of_nonneg_left (hf.first hr hv.vert hv.start (step_bound L q)) (Nat.cast_nonneg _)).trans ha
  · let q := k+((a.val:ZMod L),(0:ZMod L))
    have he : k+((a.val:ZMod L)+1,(0:ZMod L)) = q+ex L := by simp [q,ex,add_assoc]
    simp only [Track.diff,Track.delta,Bool.false_eq_true,ite_false,ite_true,Nat.cast_zero,
      Nat.cast_add,Nat.cast_one,he,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) H)]
    have hv : Corners D q := by simpa only [Nat.cast_zero] using hc a.val 0 a.isLt hh.pos
    exact (mul_le_mul_of_nonneg_left (hf.first hr hv.horiz hv.start (x_step q)) (Nat.cast_nonneg _)).trans ha
  let q := k+((a.val:ZMod L),(b.val:ZMod L))
  have hx : k+((a.val:ZMod L)+1,(b.val:ZMod L)) = q+ex L := by ext <;> simp [q,ex,add_assoc]
  have hy : k+((a.val:ZMod L),(b.val:ZMod L)+1) = q+ey L := by ext <;> simp [q,ey,add_assoc]
  have hxy : k+((a.val:ZMod L)+1,(b.val:ZMod L)+1) = q+ex L+ey L := by
    ext <;> simp [q,ex,ey,add_assoc]
  simp only [Track.diff,Track.delta,ite_true,Nat.cast_add,Nat.cast_one,hx,hy,hxy,←mul_sub,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) H)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (hf.cross q (hc a.val b.val a.isLt b.isLt)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).trans ?_
  field_simp
  linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) hH 2,
    mul_le_mul_of_nonneg_right hur (show 0 ≤ u*(L:ℝ)^2 by positivity),sq_nonneg ((H:ℝ))]


end Jet
end Moat
