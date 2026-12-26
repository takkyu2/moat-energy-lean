module

public import Moat.MosaicTorus

/-! # Fraction of active seams and the law of the block coordinate
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Mosaic
open Moat.Bath
variable {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
    {L B K : ℕ} [NeZero L] [NeZero B]
    {u v : Wave X} {i j : I} {x y : X} {a b c t n : ℝ}

open Moat.Graft
variable {s r : Quad → I} {c d : Quad → ℝ} {z : ℂ} {ε : ℝ}

namespace Ramp
variable {R : ℕ} {p : ZMod B}

def ends (R B : ℕ) [NeZero B] := univ.filter (fun p : ZMod B => ¬inside R p)

def edges (R B : ℕ) [NeZero B] := univ.filter (fun p : Site B => ¬good R p)

def fraction (R B : ℕ) : ℝ := 4*R/B

theorem count_ends (R B : ℕ) [NeZero B] : (ends R B).card ≤ 2*R := by
  have hs : (ends R B).image ZMod.val ⊆ range R ∪ Ico (B-R) B := by
    intro j hj
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
    have hn := (mem_filter.mp hp).2
    unfold inside at hn
    have := p.val_lt
    rw [mem_union,mem_range,mem_Ico]; omega
  rw [←card_image_of_injective _ (ZMod.val_injective B)]
  refine (card_le_card hs).trans ((card_union_le ..).trans ?_)
  rw [card_range,Nat.card_Ico];omega

theorem count_edges (R B : ℕ) [NeZero B] : (edges R B).card ≤ 4*R*B := by
  have hs : edges R B ⊆ ends R B ×ˢ univ ∪ univ ×ˢ ends R B := by
    intro p hp
    have hn := (mem_filter.mp hp).2
    simp only [mem_union,mem_product,ends,mem_filter,mem_univ,true_and,and_true]
    unfold good at hn
    tauto
  refine (card_le_card hs).trans ((card_union_le ..).trans ?_)
  simp only [card_product,card_univ,ZMod.card]
  exact (Nat.add_le_add (Nat.mul_le_mul_right B (count_ends R B))
    (Nat.mul_le_mul_left B (count_ends R B))).trans_eq (by ring)

omit [NeZero L] [NeZero B] in
theorem onto (h : B ∣ L) : Function.Surjective (proj h) := by
  rintro ⟨p,q⟩
  obtain ⟨x,hx⟩ := ZMod.castHom_surjective h p
  obtain ⟨y,hy⟩ := ZMod.castHom_surjective h q
  exact ⟨(x,y),Prod.ext hx hy⟩

theorem average (h : B ∣ L) (f : Site B → ℝ) :
    volume B * ∑ x : Site L, f (proj h x) = volume L * ∑ p, f p := by
  have ht (y : Site B) :
      ∑ x : Site L, f (proj h x + y) = ∑ x : Site L, f (proj h x) := by
    obtain ⟨z,rfl⟩ := onto h y
    exact Fintype.sum_equiv (Equiv.addRight z) _ _ (fun x => by simp)
  have hu (x : Site L) :
      ∑ y, f (proj h x + y) = ∑ y, f y :=
    Fintype.sum_equiv (Equiv.addLeft (proj h x)) _ _ (fun y => rfl)
  have hv := Finset.sum_congr (s₁ := univ) (s₂ := univ) rfl (fun y _ => ht y)
  rw [sum_comm] at hv
  simpa [hu,volume,sq] using hv.symm

theorem edge_size (R B : ℕ) [NeZero B] : ((edges R B).card : ℝ) ≤ volume B * fraction R B := by
  refine le_trans (b := (4:ℝ)*R*B) (by exact_mod_cast count_edges R B) ?_
  unfold volume fraction
  have : (0:ℝ) < B := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne B)
  field_simp
  exact le_of_eq (by ring)

theorem collect (R : ℕ) (h : B ∣ L) (f : Site L → ℝ) (g : Site B → ℝ)
    (hg : ∀ p, 0 ≤ g p) (ha : 0 ≤ a)
    (hi : ∀ x, good R (proj h x) → f x ≤ g (proj h x))
    (he : ∀ x, f x ≤ a) :
    ∑ x, f x ≤ volume L * ((∑ p, g p)/volume B + fraction R B * a) := by
  let k (p : Site B) := g p + if ¬good R p then a else 0
  have hf : ∑ x, f x ≤ ∑ x, k (proj h x) := by
    refine sum_le_sum fun x _ => ?_
    by_cases hx : good R (proj h x)
    · simpa [k,hx] using hi x hx
    · simpa [k,hx] using (he x).trans (le_add_of_nonneg_left (hg (proj h x)))
  refine hf.trans ?_
  apply le_of_mul_le_mul_left _ (volume_pos B)
  rw [average h, mul_left_comm (volume B)]
  refine mul_le_mul_of_nonneg_left ?_ (volume_pos L).le
  simp only [k,sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul]
  rw [mul_add,mul_div_cancel₀ _ (volume_pos B).ne',←mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (edge_size R B) ha)

theorem collect_const (R : ℕ) (h : B ∣ L) (f : Site L → ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hi : ∀ x, good R (proj h x) → f x ≤ a)
    (he : ∀ x, f x ≤ b) :
    ∑ x, f x ≤ volume L * (a + fraction R B * b) := by
  refine (collect R h f (fun _ => a) (fun _ => ha) hb hi he).trans_eq ?_
  have ht : (∑ _ : Site B, a) = volume B * a := by simp [volume,sq]
  rw [ht,mul_div_cancel_left₀ _ (volume_pos B).ne']

end Ramp
end Mosaic
end Moat
