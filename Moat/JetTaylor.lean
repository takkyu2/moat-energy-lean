module

public import Moat.JetKernel

/-! # Quadratic remainder for simultaneous horizontal and vertical motion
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


theorem y_step (Z : Finset (Site L)) (k : Site L) :
    Pane.kernel Z (k+ey L)-Pane.kernel Z k = pitch L*dy Z k := by
  rw [dy,mul_div_cancel₀ _ (pitch_pos L).ne']

theorem y_walk (hz : Frame r Z) (n : ℕ) (k : Site L) :
    |Pane.kernel Z (k+n • ey L)-Pane.kernel Z k - n*pitch L*dy Z k| ≤
      (n:ℝ)^2*pitch L*(128^2/(r^2*L)) := by
  have hv := pitch_pos L
  have hr := hz.1
  induction n with
  | zero => simp
  | succ n ih =>
    have he := walk (ey L) (dy_step hz _ hz.2.2.2.2) n k
    rw [succ_nsmul,←add_assoc,Nat.cast_succ]
    let p := k+n • ey L
    have eq : Pane.kernel Z (p+ey L)-Pane.kernel Z k-((n:ℝ)+1)*pitch L*dy Z k =
        (Pane.kernel Z p-Pane.kernel Z k-n*pitch L*dy Z k) +
          pitch L*(dy Z p-dy Z k) := by
      linear_combination y_step Z p
    rw [eq]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_of_pos hv]
    refine (add_le_add ih (mul_le_mul_of_nonneg_left he hv.le)).trans ?_
    have h₁ : 0 ≤ pitch L*(128^2/(r^2*L)) := by positivity
    linarith only [h₁,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) h₁]

theorem y_backward (hz : Frame r Z) (n : ℕ) (k : Site L) :
    |Pane.kernel Z (k-n • ey L)-Pane.kernel Z k + n*pitch L*dy Z k| ≤
      2*(n:ℝ)^2*pitch L*(128^2/(r^2*L)) := by
  let p := k-n • ey L
  have he := walk (ey L) (dy_step hz _ hz.2.2.2.2) n p
  have ht := y_walk hz n p
  have hp : p+n • ey L = k := sub_add_cancel ..
  rw [hp] at ht he
  have eq : Pane.kernel Z p-Pane.kernel Z k + n*pitch L*dy Z k =
      -(Pane.kernel Z k-Pane.kernel Z p-n*pitch L*dy Z p) +
      n*pitch L*(dy Z k-dy Z p) := by ring
  have hv := pitch_pos L
  rw [eq]
  refine (abs_add_le ..).trans ?_
  rw [abs_neg,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)*pitch L)]
  exact (add_le_add ht (mul_le_mul_of_nonneg_left he (by positivity))).trans_eq (by ring)

theorem y_taylor (hz : Frame r Z) (hy : Travel y v) (k : Site L) :
    |Pane.kernel Z (k+(0,y))-Pane.kernel Z k-v*dy Z k| ≤ 32768*(v/r)^2 := by
  have hr := hz.1
  have hv := pitch_pos L
  have hL : 0 < (L:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  obtain ⟨n,_,he⟩ := hy
  have ha : 2*(n:ℝ)^2*pitch L*(128^2/(r^2*L)) ≤ 32768*((n:ℝ)*pitch L/r)^2 := by
    have h₀ := mul_le_mul_of_nonneg_left (lpitch L) (sq_nonneg (n:ℝ))
    field_simp
    linarith only [h₀]
  have hn : n • ey L = (0,(n:ZMod L)) := by
    ext <;> simp [ey,nsmul_eq_mul]
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [←hn]
    exact (y_walk hz n k).trans ((by
      linarith only [show 0 ≤ (n:ℝ)^2*pitch L*(128^2/(r^2*L)) by positivity] :
      (n:ℝ)^2*pitch L*(128^2/(r^2*L)) ≤ 2*(n:ℝ)^2*pitch L*(128^2/(r^2*L))).trans ha)
  rw [show ((0,-(n:ZMod L)) : Site L) = -(n • ey L) by simp [hn],←sub_eq_add_neg,
    neg_mul,sub_neg_eq_add,neg_div,neg_sq]
  exact (y_backward hz n k).trans ha

theorem kernel_taylor (hz : Frame r Z) (hx : Travel z.1 u) (hy : Travel z.2 v)
    (k : Site L) :
    |Pane.kernel Z (k+z)-Pane.kernel Z k-v*dy Z k| ≤
      2048*|u|/r + 32768*(v/r)^2 := by
  have ht : gap (k+z) (k+(0,z.2)) ≤ 4*|u| := by
    simp only [gap,Prod.fst_add,Prod.snd_add,add_zero,
      show stepDist (k.2+z.2) (k.2+z.2) = 0 by simp [stepDist]]
    exact hx.step k.1
  rw [sub_sub]
  refine (abs_sub_le _ (Pane.kernel Z (k+(0,z.2))) _).trans ?_
  rw [←sub_sub (Pane.kernel Z (k+(0,z.2)))]
  exact add_le_add ((hz.lip ..).trans (div_le_div_of_nonneg_right (by linarith only [ht]) hz.1.le))
    (y_taylor hz hy k)

end Jet
end Moat
