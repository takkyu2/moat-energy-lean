module

public import Moat.CloudComm

/-! # A concrete admissible low-momentum filter on each sufficiently large torus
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


def part (L : ℕ) (r : ℝ) := segment L (r/4) ×ˢ segment L (r/4)

def pieces (L : ℕ) (r : ℝ) := part L r ∪ (part L r).image Neg.neg

def Admissible (r : ℝ) (Z : Finset (Site L)) : Prop :=
  Reflects Z ∧ 0 < (Z.card:ℝ) ∧ Z ⊆ disk L r ∧ frac (thick L r) ≤ 4000000*frac Z

omit [NeZero L] in
theorem pieces_sym (L : ℕ) (r : ℝ) : Reflects (pieces L r) := by
  intro k hk
  rcases mem_union.mp hk with hh|hh
  · exact mem_union_right _ (mem_image_of_mem _ hh)
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hh
  rw [neg_neg]
  exact mem_union_left _ hl

theorem part_bound (hr : 0 < r) (hr' : r ≤ 1/20) :
    (r^2*volume L)/1024 ≤ ((part L r).card:ℝ) ∧ part L r ⊆ disk L r := by
  obtain ⟨ha,hb⟩ := segment_size (L:=L) (by positivity : 0 < r/4) (by linarith)
  constructor
  · rw [part,card_product,Nat.cast_mul,←sq]
    exact le_trans (le_of_eq (by unfold volume;ring)) (pow_le_pow_left₀ (by positivity) ha 2)
  intro z hz
  have he : Tiny (r/4) z := ⟨hb _ (mem_product.mp hz).1,hb _ (mem_product.mp hz).2⟩
  have hh := gap_tiny 0 he
  rw [zero_add] at hh
  exact mem_filter.mpr ⟨mem_univ _,by linarith⟩

theorem admissible (hr : 0 < r) (hr' : r ≤ 1/20) (hl : 1 ≤ r*L) :
    Admissible r (pieces L r) := by
  obtain ⟨ha,hb⟩ := part_bound (L:=L) hr hr'
  have hv := volume_pos L
  have hh : (r^2*volume L)/1024 ≤ ((pieces L r).card:ℝ) :=
    ha.trans (Nat.cast_le.mpr (card_le_card (subset_union_left)))
  refine ⟨pieces_sym _ _,lt_of_lt_of_le (by positivity) hh,?_,?_⟩
  · intro z hz
    rcases mem_union.mp hz with he|he
    · exact hb he
    obtain ⟨k,hk,rfl⟩ := mem_image.mp he
    exact mem_filter.mpr ⟨mem_univ _,(gap_neg k).trans_le (mem_filter.mp (hb hk)).2⟩
  rw [frac,frac,thick,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hv.le
  have he := disk_card (by positivity : 0 < 10*r) (by linarith) (by linarith : 1 ≤ 10*r*L)
  linarith only [he,hh,Nat.cast_nonneg (α:=ℝ) (pieces L r).card]

theorem Admissible.K_bound (h : Admissible r Z) (x : Site L) :
    ∑ y, |K Z (thick L r) x y| ≤ 4000000 :=
  K_sum h.1 (disk_reflects L (10*r)) h.2.1 h.2.2.2 x

theorem Admissible.values (h : Admissible r Z) :
    UnitMask (plateau Z (thick L r)) ∧
    (∀ k, gap k 0 ≤ 2*r → plateau Z (thick L r) k = 1) ∧
    (∀ k, 18*r < gap k 0 → plateau Z (thick L r) k = 0) :=
  plateau_values h.2.1 h.2.2.1

theorem Admissible.created {I : Type} [Fintype I] {B : Site L → I → (Bool × Site L) → ℂ}
    (hz : Admissible r Z) (ht : 0 < t) (htr : t ≤ r) (ht' : t ≤ 1/100) (hl : 1 ≤ t*L)
    (hg : UnitMask g) (he : ∀ k, g k ≠ 0 → k ∈ shell L t)
    (hb : 0 < b) (ha : 0 < a) (hf : ∀ y, weight (Record.channel f y) ≤ a)
    (h : ∀ y, Guard.Included (Guard.list b (M Z y) (Record.channel g)) (B y))
    (x : Site L) (φ : Ink L) :
    ‖∑ y, (K Z (thick L r) x y:ℂ) • raise (Record.channel g y)
        (Guard.profile (Record.channel f) B ha φ y)‖^2 ≤
      (192*r*t*4000000/a + 4000000^3/b^2)*‖φ‖^2 :=
  filtered_bound hz.1 (disk_reflects L (10*r)) hz.2.1 hz.2.2.1
    (covers (ht.trans_le htr) hz.2.2.1) (by norm_num) hz.2.2.2 ht htr ht' hl hg he hb ha hf h x φ

end Cloud
end Moat
