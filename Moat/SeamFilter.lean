module

public import Moat.Seam

/-! # A bounded Fourier cutoff at the seam without a parity restriction on the torus
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Seam
open Moat.Opposite
open Moat.Chords Moat.Across Moat.Aperture
variable {L : ℕ} [NeZero L] {k l P Q : Site L} {d r t h u v x y z : ℝ}


open Moat.Spectral Moat.Dual Moat.Cloud Moat.Record
variable {N : ℕ} {ψ : Wave (Site L)} {rep : Repulsion}
    {Z Y : Finset (Site L)} {T U : Tag L}
    {a b : ℝ} {f m : Site L → ℝ}

variable {δ : ℝ}


open Moat.Localized
variable {p q : ZMod L}

def slab (L : ℕ) [NeZero L] (d : ℝ) : Finset (Site L) :=
  (Chords.segment L (d^2)) ×ˢ univ

def edge (L : ℕ) [NeZero L] (d : ℝ) : Finset (Site L) :=
  (univ.filter fun x => Seam.width x ≤ 50*d^2) ×ˢ univ

def filterπ (L : ℕ) [NeZero L] (d : ℝ) := Cloud.avg (slab L d) (base (edge L d))

theorem slab_card (L : ℕ) [NeZero L] (hd : 0 < d) (hd' : d ≤ 1) :
    d^2 * volume L ≤ 8 * (slab L d).card := by
  have he := (segment_size (L:=L) (sq_pos_of_pos hd) (by nlinarith)).1
  rw [slab,card_product,card_univ,ZMod.card,Nat.cast_mul,volume]
  linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg L)]

theorem edge_card (hd : 0 < d) (hd' : d ≤ 1/1000) (hl : 1 ≤ d^2*L) :
    ((edge L d).card:ℝ) ≤ 1200*d^2*volume L := by
  let W := univ.filter fun x : ZMod L => Seam.width x ≤ 50*d^2
  have hW : (W.card:ℝ) ≤ 6*(200*d^2)*L := by
    rcases eq_empty_or_nonempty W with hw|⟨p,hp⟩
    · rw [hw,card_empty,Nat.cast_zero];positivity
    refine le_trans ?_ (Side.arc_card 0 (by positivity : 0 < 200*d^2)
      (show 1 ≤ 200*d^2*L by linarith))
    have hsub : W.image (fun x => x-p) ⊆ Side.arc L 0 (200*d^2) := by
      intro x hx
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
      have ha : stepDist q p ≤ 100*d^2 := by
        have hs := (mem_filter.mp hq).2
        have ht := (mem_filter.mp hp).2
        unfold Seam.width at hs ht
        rw [stepDist]
        linarith only [hs,ht,abs_sub (s q) (s p),abs_sub (1+c q) (1+c p),
          show |1+c q| = 1+c q from abs_of_nonneg (by linarith [(abs_le.mp (c_range q)).1]),
          show |1+c p| = 1+c p from abs_of_nonneg (by linarith [(abs_le.mp (c_range p)).1]),
          show |1+c q-(1+c p)| = |c q-c p| by ring_nf]
      have hr := rotation q p (-p)
      rw [add_neg_cancel,←sub_eq_add_neg,base_step] at hr
      exact mem_filter.mpr ⟨mem_univ _,by
        linarith only [hr,ha,abs_nonneg (s (q-p)),pow_le_pow_left₀ hd.le hd' 2],
        by rw [sub_zero];linarith only [hr,ha,(abs_le.mp (c_range (q-p))).2]⟩
    exact_mod_cast le_trans (card_image_of_injective W (show Function.Injective (fun q : ZMod L => q-p) from fun _ _ h => sub_left_inj.mp h)).symm.le
      (card_le_card hsub)
  change ((W ×ˢ (univ : Finset (ZMod L))).card:ℝ) ≤ _
  rw [card_product,card_univ,ZMod.card,Nat.cast_mul,volume]
  linarith only [mul_le_mul_of_nonneg_right hW (Nat.cast_nonneg L)]

theorem edge_shift (p q : ZMod L) (hh : |angle q| ≤ d^2) :
    |Seam.width (p-q)-Seam.width p| ≤ 2*d^2 := by
  have hs := trig_step (p-q) q
  rw [sub_add_cancel] at hs
  have hg := abs_le.mp ((abs_abs_sub_abs_le_abs_sub _ _).trans (hs.2.trans hh))
  rw [Seam.width,Seam.width,abs_le]
  constructor <;> linarith only [hg,abs_le.mp (hs.1.trans hh)]

theorem values (hd : 0 < d) (hd' : d ≤ 1/1000) (P : Site L) :
    (Seam.width P.1 ≤ 36*d^2 → filterπ L d P = 1) ∧
    (100*d^2 < Seam.width P.1 → filterπ L d P = 0) := by
  have hh (z : Site L) (hz : z ∈ slab L d) := edge_shift P.1 z.1
    ((segment_size (sq_pos_of_pos hd) (by nlinarith)).2 _ (mem_product.mp hz).1)
  have hz : 0 < ((slab L d).card:ℝ) := by
    linarith only [slab_card L hd (by linarith),mul_pos (sq_pos_of_pos hd) (volume_pos L)]
  unfold filterπ Cloud.avg
  constructor
  · intro hp
    rw [div_eq_iff hz.ne',one_mul]
    conv => rhs;rw [←mul_one ((slab L d).card:ℝ),←nsmul_eq_mul,←sum_const]
    refine sum_congr rfl fun z h => ite_eq_left (mem_product.mpr ⟨mem_filter.mpr
      ⟨mem_univ _,?_⟩,mem_univ _⟩)
    change Seam.width (P.1-z.1) ≤ _
    linarith only [hp,abs_le.mp (hh z h),sq_nonneg d]
  intro hp
  rw [div_eq_zero_iff]
  refine Or.inl (sum_eq_zero fun z h => ite_eq_right ?_)
  intro he
  have ha : Seam.width (P.1-z.1) ≤ 50*d^2 := (mem_filter.mp (mem_product.mp he).1).2
  linarith only [hp,abs_le.mp (hh z h),sq_nonneg d,ha]

end Seam
end Moat
