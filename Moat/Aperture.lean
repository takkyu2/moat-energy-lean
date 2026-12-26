module

public import Moat.Wing

/-! # Small translations, reproducing weights and the angular support of a pair
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Aperture
open Moat.Chords Moat.Side Moat.Across Moat.Spectral Moat.Localized Moat.Dual
variable {L : ℕ} [NeZero L] {k l q z : Site L} {Z Y : Finset (Site L)} {d t r u v : ℝ}


def disk (L : ℕ) [NeZero L] (d : ℝ) :=
  univ.filter fun k : Site L => gap k 0 ≤ d

theorem disk_card (hd : 0 < d) (hd' : d ≤ 1/2) (hl : 1 ≤ d*L) :
    ((disk L d).card : ℝ) ≤ 36*d^2*volume L := by
  have aux (x : ZMod L) (h : stepDist x 0 ≤ d) : x ∈ arc L 0 d := by
    have hx : c (0:ZMod L) = (1:ℝ) ∧ s (0:ZMod L) = 0 := by simp [c,s,angle]
    rw [stepDist,hx.1,hx.2] at h
    exact mem_filter.mpr ⟨mem_univ _,by linarith [abs_le.mp (le_refl |c x-1|), abs_nonneg (s x-0)],by linarith [abs_nonneg (c x-1)]⟩
  have he : disk L d ⊆ arc L 0 d ×ˢ arc L 0 d := by
    intro p hp
    have hh := (mem_filter.mp hp).2
    exact mem_product.mpr ⟨aux p.1 ((le_add_of_nonneg_right (step_nonneg ..)).trans hh),
      aux p.2 ((le_add_of_nonneg_left (step_nonneg ..)).trans hh)⟩
  refine (Nat.cast_le.mpr (card_le_card he)).trans ?_
  rw [card_product,Nat.cast_mul,←sq]
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (arc_card 0 hd hl) 2).trans_eq
    (by unfold volume;ring)

theorem gap_sub (k l : Site L) : gap (k-l) 0 ≤ 2*gap k l := by
  simpa only [sub_eq_add_neg,add_neg_cancel] using gap_shift k l (-l)

omit [NeZero L] in
theorem pad_le (hz : 0 < (Z.card:ℝ)) (Y : Finset (Site L)) (k l : Site L) :
    pad Z Y l k ≤ 1 := by
  rw [pad,div_le_iff₀ hz,one_mul]
  have he (z : Site L) : (∑ b ∈ Y, if l+z-b=k then (1:ℝ) else 0) ≤ 1 := by
    simp only [show ∀ b : Site L, l+z-b=k ↔ l+z-k=b from fun b => by rw [sub_eq_iff_eq_add,sub_eq_iff_eq_add,add_comm k b]]
    rw [sum_ite_eq]
    split <;> norm_num
  simpa using sum_le_sum (s:=Z) fun z _ => he z

theorem pad_center (hz : 0 < (Z.card:ℝ))
    (hs : ∀ z ∈ Z, Tiny (d/4) z) (hk : gap k l ≤ d) :
    1 ≤ pad Z (disk L (4*d)) l k := by
  rw [pad,le_div_iff₀ hz,one_mul]
  conv => lhs;rw [←mul_one (Z.card:ℝ),←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro z h
  have hb : l+z-k ∈ disk L (4*d) := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    linarith only [gap_sub (l+z) k,gap_tri (l+z) l k,gap_tiny l (hs _ h),gap_comm k l,hk]
  refine le_trans ?_ (single_le_sum
    (f:=fun b => if l+z-b = k then (1:ℝ) else 0) (fun _ _ => by positivity) hb)
  simp

theorem pad_support (hs : ∀ z ∈ Z, Tiny (d/4) z)
    (hk : pad Z (disk L (4*d)) l k ≠ 0) : gap k l ≤ 9*d := by
  by_contra! hn
  apply hk
  rw [pad,show (∑ z ∈ Z, ∑ b ∈ disk L (4*d), if l+z-b = k then (1:ℝ) else 0) = 0 from ?_,zero_div]
  apply sum_eq_zero
  intro z hz
  apply sum_eq_zero
  intro b hb
  apply ite_eq_right
  rintro rfl
  have he : gap (l+z-b) (l+z) ≤ 2*gap b 0 := by
    simpa only [add_sub_cancel,zero_add,gap_comm (l+z) (l+z-b)] using
      gap_shift b 0 (l+z-b)
  linarith only [hn,he,gap_tri (l+z-b) (l+z) l,gap_tiny l (hs _ hz),(mem_filter.mp hb).2]

theorem coupling {A : ℝ} (hz : 0 < (Z.card:ℝ)) (ha : 0 ≤ A) (hy : (Y.card:ℝ) ≤ A^2*Z.card)
    (l : Site L) :
    Coupling (packet (pad Z Y l)) A := by
  refine ⟨fun x y => ?_,fun y => ?_⟩
  · rw [pad_norm,pad_norm,kernel_swap Z x y,kernel_swap Y x y]
  simp_rw [pad_norm,kernel_swap _ _ y]
  rw [←mul_sum]
  have hp := volume_pos L
  refine (mul_le_mul_of_nonneg_left
    (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) (by positivity : 0 ≤ volume L/Z.card)).trans ?_
  change volume L/Z.card * (√(weight (kernel Z y)) * √(weight (kernel Y y))) ≤ A
  rw [kernel_weight,kernel_weight]
  refine le_of_sq_le_sq ?_ ha
  rw [mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  field_simp
  linarith only [hy]


def Reproduces (d : ℝ) (l : Site L) (p : Site L → ℝ) :=
  UnitMask p ∧ (∀ k, gap k l ≤ d → 1 ≤ p k) ∧
    (∀ k, p k ≠ 0 → gap k l ≤ 9*d) ∧ Coupling (packet p) 1024

theorem weight_exists (hd : 0 < d) (hd' : d ≤ 1/8) (hl : 4 ≤ d*L) (l : Site L) :
    ∃ p, Reproduces d l p := by
  obtain ⟨Z,hz,hs,hw,_⟩ := shift_box (L:=L) (by positivity : 0 < d/4) (by linarith)
    (by linarith)
  refine ⟨pad Z (disk L (4*d)) l,fun k => ⟨pad_nonneg ..,pad_le hz _ _ _⟩,
    fun _ => pad_center hz hs,fun _ => pad_support hs,coupling hz (by norm_num) ?_ l⟩
  have hv := volume_pos L
  have hh := pow_le_pow_left₀ (sqrt_nonneg _) hw 2
  rw [sq_sqrt (by positivity)] at hh
  field_simp at hh
  refine (disk_card (by positivity : 0 < 4*d) (by linarith) (by linarith : 1 ≤ 4*d*L)).trans ?_
  linarith only [hh,hz]

end Aperture
end Moat
