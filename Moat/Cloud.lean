module

public import Moat.ApertureCount

/-! # Compact plateau filters on the finite torus
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Cloud
open Moat.Chords Moat.Spectral Moat.Across Moat.Aperture Moat.Localized
variable {L : ℕ} [NeZero L] {Z Y : Finset (Site L)} {d t r a b : ℝ}
    {k l q z : Site L} {f g : Site L → ℝ}


def Reflects (Z : Finset (Site L)) := ∀ z ∈ Z, -z ∈ Z

def thick (L : ℕ) [NeZero L] (r : ℝ) : Finset (Site L) := disk L (10*r)

def base (Z : Finset (Site L)) (k : Site L) : ℝ := if k ∈ Z then 1 else 0

def avg (Z : Finset (Site L)) (f : Site L → ℝ) (k : Site L) :=
  (∑ z ∈ Z, f (k-z))/Z.card

def soften (Z : Finset (Site L)) (f : Site L → ℝ) : ℕ → Site L → ℝ
  | 0 => f
  | j+1 => avg Z (soften Z f j)

def plateau (Z Y : Finset (Site L)) := soften Z (base Y) 4

theorem gap_neg (k : Site L) : gap (-k) 0 = gap k 0 := by
  have he (x : ZMod L) : c (-x) = c x ∧ s (-x) = -s x := by
    have hh := trig_sum x (-x)
    rw [add_neg_cancel,show c (0:ZMod L) = 1 by simp [c,angle],
      show s (0:ZMod L) = 0 by simp [s,angle]] at hh
    constructor
    · linear_combination -c (-x) * cs x - c x * hh.1 - s x * hh.2
    linear_combination -s (-x) * cs x + s x * hh.1 - c x * hh.2
  simp [gap,stepDist,(he _).1,(he _).2,show s (0:ZMod L) = 0 by simp [s,angle]]

theorem disk_reflects (L : ℕ) [NeZero L] (r : ℝ) : Reflects (disk L r) := by
  intro z hz
  exact mem_filter.mpr ⟨mem_univ _,(gap_neg _).trans_le (mem_filter.mp hz).2⟩

theorem gap_back (k z : Site L) : gap (k-z) k ≤ 2*gap z 0 := by
  simpa only [sub_eq_add_neg,zero_add,add_comm (-z),gap_neg] using gap_shift (-z) 0 k

omit [NeZero L] in
theorem avg_unit (Z : Finset (Site L)) (hf : UnitMask f) : UnitMask (avg Z f) := by
  intro k
  refine ⟨div_nonneg (sum_nonneg (fun z _ => (hf _).1)) (Nat.cast_nonneg _),
    div_le_of_le_mul₀ (Nat.cast_nonneg _) zero_le_one ?_⟩
  simpa using sum_le_sum (s:=Z) fun z _ => (hf (k-z)).2

omit [NeZero L] in
theorem base_unit (Y : Finset (Site L)) : UnitMask (base Y) := by
  intro k
  unfold base
  split <;> norm_num

omit [NeZero L] in
theorem soften_unit (Z : Finset (Site L)) (hf : UnitMask f) (j : ℕ) :
    UnitMask (soften Z f j) := by
  induction j with
  | zero => exact hf
  | succ j ih => exact avg_unit Z ih

theorem core (hz : 0 < (Z.card:ℝ)) (hs : Z ⊆ disk L r)
    (j : ℕ) (hk : gap k 0 + 2*j*r ≤ 10*r) :
    soften Z (base (thick L r)) j k = 1 := by
  induction j generalizing k with
  | zero =>
    simp only [Nat.cast_zero,mul_zero,zero_mul,add_zero] at hk
    exact ite_eq_left (mem_filter.mpr ⟨mem_univ _,hk⟩ : k ∈ thick L r)
  | succ j ih =>
    rw [soften,avg,div_eq_iff hz.ne',one_mul]
    conv => rhs;rw [←mul_one (Z.card:ℝ),←nsmul_eq_mul,←sum_const]
    apply sum_congr rfl
    intro z h
    apply ih
    push_cast at hk
    linarith only [hk,gap_tri (k-z) k 0,gap_back k z,(mem_filter.mp (hs h)).2]

theorem boundary (hs : Z ⊆ disk L r) (j : ℕ) (hk : soften Z (base (thick L r)) j k ≠ 0) :
    gap k 0 ≤ 10*r+2*j*r := by
  induction j generalizing k with
  | zero =>
    have he : k ∈ thick L r := by
      by_contra hn
      simp [soften,base,hn] at hk
    simpa using (mem_filter.mp he).2
  | succ j ih =>
    rw [soften,avg] at hk
    obtain ⟨z,hz,h⟩ := exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul (by
      rwa [←div_eq_mul_inv] : (∑ z ∈ Z, soften Z (base (thick L r)) j (k-z)) * (Z.card:ℝ)⁻¹ ≠ 0))
    push_cast
    linarith only [ih h,gap_tri k (k-z) 0,gap_comm k (k-z),gap_back k z,(mem_filter.mp (hs hz)).2]

theorem plateau_values (hz : 0 < (Z.card:ℝ)) (hs : Z ⊆ disk L r) :
    UnitMask (plateau Z (thick L r)) ∧
    (∀ k, gap k 0 ≤ 2*r → plateau Z (thick L r) k = 1) ∧
    (∀ k, 18*r < gap k 0 → plateau Z (thick L r) k = 0) := by
  refine ⟨soften_unit _ (base_unit _) _,fun k hk => core hz hs 4 ?_,fun k hk => ?_⟩
  · norm_num;linarith
  by_contra hn
  have he := boundary hs 4 hn
  norm_num at he
  linarith

end Cloud
end Moat
