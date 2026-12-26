module

public import Moat.OppositeTest

/-! # A periodic grid distance measured by coordinate steps
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Pane
open Moat.Chords Moat.Cloud Moat.Across Moat.Aperture Moat.Spectral
variable {L : ℕ} [NeZero L] {k l q v z : Site L}
    {Z Y : Finset (Site L)} {r d t A B : ℝ} {f g : Site L → ℝ}


theorem short_path (x : ZMod L) : ∃ n : ℕ,
    ((n:ZMod L) = x ∨ (n:ZMod L) = -x) ∧ (n:ℝ) ≤ 2*stepDist x 0*L := by
  have hz : angle (0:ZMod L) = 0 := by simp [angle]
  have hL : 0 < (L:ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have ha (p : ZMod L) (h : angle p ≤ π) : (p.val:ℝ) ≤ 2*stepDist p 0*L := by
    by_cases hc : 1/4 ≤ c p
    · have hm := Side.sin_separation p 0 (iff_of_true h (by rw [hz];exact pi_pos.le)) hc
        (by norm_num [c,hz]) (show |s p-0| ≤ stepDist p 0 by rw [sub_zero];exact Opposite.sine_bound p)
        (by simpa [s,hz] using step_nonneg p 0)
      simpa only [ZMod.val_zero,Nat.cast_zero,sub_zero] using hm
    have hk : (p.val:ℝ) < L := by exact_mod_cast ZMod.val_lt p
    rw [Opposite.base_step]
    linarith only [hk,mul_le_mul_of_nonneg_right (not_le.mp hc).le hL.le,hL,
      mul_nonneg (abs_nonneg (s p)) hL.le]
  rcases le_or_gt (angle x) π with h|h
  · exact ⟨x.val,Or.inl (ZMod.natCast_zmod_val _),ha x h⟩
  have hn : x ≠ 0 := by intro he;rw [he,hz] at h;linarith [pi_pos]
  let : NeZero x := ⟨hn⟩
  have ht : angle (-x) = 2*π-angle x := by
    rw [angle,ZMod.val_neg_of_ne_zero,Nat.cast_sub (ZMod.val_lt _).le,angle]
    field_simp
  have he := ha (-x) (by linarith)
  have hg : stepDist (-x) 0 = stepDist x 0 := by
    simpa [gap] using gap_neg ((x,0):Site L)
  rw [hg] at he
  exact ⟨(-x).val,Or.inr (ZMod.natCast_zmod_val _),he⟩

omit [NeZero L] in
theorem walk (v : Site L) (h : ∀ k, |f (k+v)-f k| ≤ A) (n : ℕ) (k : Site L) :
    |f (k+n • v)-f k| ≤ n*A := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul,←add_assoc,Nat.cast_succ,add_mul,one_mul,add_comm ((n:ℝ)*A)]
    exact (abs_sub_le _ (f (k+n • v)) _).trans (add_le_add (h _) ih)

theorem along (x : ZMod L) (hA : 0 ≤ A) (g : ZMod L →+ Site L)
    (h : ∀ k, |f (k+g 1)-f k| ≤ A) (k : Site L) :
    |f (k+g x)-f k| ≤ 2*stepDist x 0*L*A := by
  obtain ⟨n,hx,hn⟩ := short_path x
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hn hA)
  have hm : n • g 1 = g (n:ZMod L) := by rw [←map_nsmul,nsmul_eq_mul,mul_one]
  rcases hx with he|he
  · simpa only [hm,he] using walk _ h n k
  rw [abs_sub_comm]
  simpa only [hm,he,map_neg,add_neg_cancel_right] using walk _ h n (k+g x)

theorem lipschitz (hA : 0 ≤ A) (hx : ∀ k, |f (k+ex L)-f k| ≤ A)
    (hy : ∀ k, |f (k+ey L)-f k| ≤ A) (k q : Site L) :
    |f k-f q| ≤ 4*gap k q*L*A := by
  let gx : ZMod L →+ Site L := ⟨⟨fun x => (x,0),rfl⟩,fun x y => by simp⟩
  let gy : ZMod L →+ Site L := ⟨⟨fun y => (0,y),rfl⟩,fun x y => by simp⟩
  let v := q+gx (k-q).1
  have he : v + gy (k-q).2 = k := by ext <;> simp [v,gx,gy]
  have hy' := along (f:=f) (k-q).2 hA gy hy v
  rw [he] at hy'
  refine (abs_sub_le _ (f v) _).trans
    ((add_le_add hy' (along (k-q).1 hA gx hx q)).trans ?_)
  have hh := mul_le_mul_of_nonneg_right (gap_sub k q)
    (mul_nonneg (Nat.cast_nonneg L) hA)
  rw [gap,Prod.fst_zero,Prod.snd_zero] at hh
  linarith only [hh]

end Pane
end Moat
