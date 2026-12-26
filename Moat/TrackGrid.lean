module

public import Moat.LensCells
public import Moat.ApertureCount

/-! # Finite differences inside overlapping lattice cells
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Track
open Moat.Chords Moat.Localized Moat.Spectral Moat.Dual
variable {L H : ℕ} [NeZero L] {I : Type} [Fintype I]
    {c p k q z : Site L} {Z S R : Finset (Site L)}
    {T : Family L Unit I} {ψ : Wave (Site L)}
    {a b d r t s u v w A D : ℝ}


abbrev Ix (H : ℕ) := Fin H × Bool
abbrev Key (L H : ℕ) := Site L × Ix H × Ix H

def delta (i : Ix H) (f : ℕ → ℝ) :=
  if i.2 then (H:ℝ)*(f (i.1.val+1)-f i.1.val) else f 0

def take (i : Ix H) (n : ℕ) : ℝ :=
  if i.2 then if i.1.val < n then 1 else 0 else 1

theorem take_cases (i : Ix H) (n : ℕ) : take i n = 0 ∨ take i n = 1 := by
  unfold take
  split <;> simp
  omega

theorem delta_sum {n : ℕ} (h : n ≤ H) (f : ℕ → ℝ) :
    ∑ i : Ix H, take i n * delta i f = H*f n := by
  have he : (range H).filter (fun i => i < n) = range n := by
    ext k
    simp only [mem_filter,mem_range]
    omega
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,take,delta,Bool.false_eq_true,ite_true,ite_false,
    ite_mul,one_mul,zero_mul,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < n then (H:ℝ)*(f (i+1)-f i) else 0),
    ←sum_filter,he,←mul_sum,sum_range_sub]
  ring

def Offset (H : ℕ) (c q : Site L) := (q-c).1.val < H ∧ (q-c).2.val < H

def box (H : ℕ) (c : Site L) (R : Finset (Site L)) :=
  R.filter fun q => Offset H c q

def starts (H : ℕ) (q : Site L) := univ.filter fun c => Offset H c q

theorem starts_count (hh : H ≤ L) (q : Site L) : (starts H q).card = H^2 := by
  let f : ℕ × ℕ → Site L := fun n => q-((n.1:ZMod L),(n.2:ZMod L))
  have he (i : ℕ × ℕ) (hi : i ∈ range H ×ˢ range H) :
      (q-f i).1.val = i.1 ∧ (q-f i).2.val = i.2 := by
    unfold f
    rw [sub_sub_cancel]
    exact ⟨ZMod.val_natCast_of_lt ((mem_range.mp (mem_product.mp hi).1).trans_le hh),
      ZMod.val_natCast_of_lt ((mem_range.mp (mem_product.mp hi).2).trans_le hh)⟩
  have ha : starts H q = (range H ×ˢ range H).image f := by
    ext c
    simp only [starts,mem_filter,mem_univ,true_and,mem_image]
    unfold Offset
    constructor
    · intro hc
      exact ⟨((q-c).1.val,(q-c).2.val),mem_product.mpr ⟨mem_range.mpr hc.1,mem_range.mpr hc.2⟩,
        by simp only [f,ZMod.natCast_zmod_val,Prod.mk.eta,sub_sub_cancel]⟩
    rintro ⟨i,hi,rfl⟩
    rw [(he _ hi).1,(he _ hi).2]
    exact ⟨mem_range.mp (mem_product.mp hi).1,mem_range.mp (mem_product.mp hi).2⟩
  have hf : Set.InjOn f ↑(range H ×ˢ range H) := by
    intro i hi j hj hx
    have hm := he _ hi
    rw [hx,(he _ hj).1,(he _ hj).2] at hm
    exact Prod.ext hm.1.symm hm.2.symm
  rw [ha,card_image_of_injOn hf,card_product,card_range,sq]

def diff (c : Site L) (i j : Ix H) (f : Site L → ℝ) :=
  delta i fun m => delta j fun n => f (c+((m:ZMod L),(n:ZMod L)))

def band (R : Finset (Site L)) (y : Key L H) (q : Site L) : ℝ :=
  if q ∈ box H y.1 R then take y.2.1 (q-y.1).1.val * take y.2.2 (q-y.1).2.val else 0

theorem diff_sum (hq : q ∈ box H c R) (f : Site L → ℝ) :
    ∑ i : Ix H, ∑ j : Ix H, band R (c,i,j) q * diff c i j f = (H:ℝ)^2 * f q := by
  let g (m n : ℕ) := f (c+((m:ZMod L),(n:ZMod L)))
  have hh (m : ℕ) := delta_sum (Nat.le_of_lt (mem_filter.mp hq).2.2) (g m)
  have h₀ (i : Ix H) :
      ∑ j : Ix H, take j (q-c).2.val * diff c i j f =
      (H:ℝ) * delta i (fun m => g m (q-c).2.val) := by
    change ∑ j : Ix H, take j (q-c).2.val * delta i (fun m => delta j (g m)) = _
    by_cases hi : i.2 = true
    · have ha (f : ℕ → ℝ) : delta i f = (H:ℝ)*(f (i.1.val+1)-f i.1.val) := ite_eq_left hi
      simp only [ha,mul_left_comm (take _ _) (H:ℝ),←mul_sum]
      simp only [mul_sub,sum_sub_distrib,hh]
    have ha (f : ℕ → ℝ) : delta i f = f 0 := ite_eq_right hi
    simpa only [ha] using hh 0
  simp only [band,ite_eq_left hq,mul_assoc,←mul_sum,h₀,mul_left_comm (take _ _) (H:ℝ)]
  rw [delta_sum (Nat.le_of_lt (mem_filter.mp hq).2.1)]
  simp only [g,ZMod.natCast_zmod_val,Prod.mk.eta,add_sub_cancel,sq,mul_assoc]

end Track
end Moat
