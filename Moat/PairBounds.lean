module

public import Moat.DoublePut

/-! # Hilbert–Schmidt, contraction and entrywise norms of a pair tensor
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace HC
variable {X : Type} [Fintype X]

def tr (V : Pair X) : Pair X := fun i j => V j i

def flat (V : Pair X) : X × X → ℂ := fun p => V p.1 p.2

theorem hs_eq (V : Pair X) : hsNorm V = rms (flat V) := by
  simp only [hsNorm,rms,weight,Fintype.sum_prod_type,flat]

theorem mass₂_eq (V : Pair X) : mass₂ V = size (flat V) := by
  simp only [mass₂,size,Fintype.sum_prod_type,flat]

theorem hs_tr (V : Pair X) : hsNorm (tr V) = hsNorm V := by
  simp only [hsNorm,weight,tr]
  rw [sum_comm]

theorem mass₂_tr (V : Pair X) : mass₂ (tr V) = mass₂ V := by
  simp only [mass₂,size,tr]
  rw [sum_comm]

theorem hs_add (V W : Pair X) : hsNorm (V+W) ≤ hsNorm V + hsNorm W := by
  rw [hs_eq,hs_eq,hs_eq]
  exact rms_add (flat V) (flat W)

theorem mass₂_add (V W : Pair X) : mass₂ (V+W) ≤ mass₂ V + mass₂ W := by
  rw [mass₂_eq,mass₂_eq,mass₂_eq]
  exact size_add (flat V) (flat W)

theorem hs_smul (z : ℂ) (V : Pair X) : hsNorm (z • V) = ‖z‖ * hsNorm V := by
  rw [hs_eq,hs_eq]; exact rms_smul z (flat V)

theorem mass₂_smul (z : ℂ) (V : Pair X) : mass₂ (z • V) = ‖z‖ * mass₂ V := by
  rw [mass₂_eq,mass₂_eq]; exact size_smul z (flat V)

theorem contract_add (m : X → ℂ) (V W : Pair X) :
    contract (V+W) m = contract V m + contract W m := by
  funext i
  simp [contract,add_mul,sum_add_distrib]

theorem contract_smul (m : X → ℂ) (z : ℂ) (V : Pair X) :
    contract (z • V) m = conj z • contract V m := by
  funext i
  simp [contract,mul_assoc,mul_sum]

/-- Bounds on both orientations, to transfer estimates under symmetrization. -/
structure PairBounds (m : X → ℂ) (V : Pair X) (H C S : ℝ) : Prop where
  hs : hsNorm V ≤ H
  row : rms (contract V m) ≤ C
  col : rms (contract (tr V) m) ≤ C
  sum : mass₂ V ≤ S

namespace PairBounds
variable {m : X → ℂ} {V W : Pair X} {H C S H' C' S' : ℝ}

theorem mono (h : PairBounds m V H C S) (hh : H ≤ H') (hc : C ≤ C') (hs : S ≤ S') :
    PairBounds m V H' C' S' :=
  ⟨h.hs.trans hh,h.row.trans hc,h.col.trans hc,h.sum.trans hs⟩

theorem swap (h : PairBounds m V H C S) : PairBounds m (tr V) H C S :=
  ⟨(hs_tr _).trans_le h.hs,h.col,h.row,(mass₂_tr _).trans_le h.sum⟩

theorem add (h : PairBounds m V H C S) (g : PairBounds m W H' C' S') :
    PairBounds m (V+W) (H+H') (C+C') (S+S') := by
  refine ⟨(hs_add _ _).trans (add_le_add h.hs g.hs),?_,?_,
    (mass₂_add _ _).trans (add_le_add h.sum g.sum)⟩
  · rw [contract_add]; exact (rms_add _ _).trans (add_le_add h.row g.row)
  · change rms (contract (tr V + tr W) m) ≤ _
    rw [contract_add]; exact (rms_add _ _).trans (add_le_add h.col g.col)

theorem smul (h : PairBounds m V H C S) (z : ℂ) :
    PairBounds m (z • V) (‖z‖*H) (‖z‖*C) (‖z‖*S) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [hs_smul]; exact mul_le_mul_of_nonneg_left h.hs (norm_nonneg _)
  · rw [contract_smul,rms_smul,Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left h.row (norm_nonneg _)
  · change rms (contract (z • tr V) m) ≤ _
    rw [contract_smul,rms_smul,Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left h.col (norm_nonneg _)
  · rw [mass₂_smul]; exact mul_le_mul_of_nonneg_left h.sum (norm_nonneg _)

theorem neg (h : PairBounds m V H C S) : PairBounds m (-V) H C S := by
  simpa using h.smul (-1 : ℂ)

theorem symmNeg (h : PairBounds m V H C S) :
    PairBounds m (-(V + tr V)) (2*H) (2*C) (2*S) := by
  simpa only [two_mul] using (h.add h.swap).neg

theorem zero (m : X → ℂ) : PairBounds m (0 : Pair X) 0 0 0 := by
  constructor <;> simp [tr,hsNorm,mass₂,rms,contract,weight,size]

theorem finSum {I : Type} {s : Finset I} {f : I → Pair X} {h c r : I → ℝ}
    (hb : ∀ i ∈ s, PairBounds m (f i) (h i) (c i) (r i)) :
    PairBounds m (∑ i ∈ s, f i) (∑ i ∈ s, h i) (∑ i ∈ s, c i) (∑ i ∈ s, r i) := by
  induction s using Finset.induction_on with
  | empty => simpa using zero m
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (hb i (mem_insert_self _ _)).add (ih fun j hj => hb j (mem_insert_of_mem hj))

end PairBounds
theorem row_hs {V : Pair X} {x : X → ℂ} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ i, rms (V i) ≤ ‖x i‖ * a) : hsNorm V ≤ rms x * a := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (rms_nonneg _) ha)
  rw [hs_sq,mul_pow,rms_sq,weight,sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [← rms_sq,← mul_pow]
  exact pow_le_pow_left₀ (rms_nonneg _) (h i) _

theorem rms_le_rows {x y : X → ℂ} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ i, ‖x i‖ ≤ ‖y i‖ * a) : rms x ≤ rms y * a := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (rms_nonneg _) ha)
  rw [rms_sq,mul_pow,rms_sq,weight,weight,sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [←mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h i) _

theorem rms_sum_le {I : Type} {s : Finset I} (f : I → X → ℂ) :
    rms (∑ i ∈ s, f i) ≤ ∑ i ∈ s, rms (f i) := by
  simp only [rms_toLp,WithLp.toLp_sum]
  exact norm_sum_le _ _

def rowField (x : X → ℂ) (V : Pair X) : Pair X := fun i => x i • V i

theorem hs_rowField {x : X → ℂ} {V : Pair X} {a : ℝ} (ha : 0 ≤ a)
    (hv : ∀ i, rms (V i) ≤ a) : hsNorm (rowField x V) ≤ rms x * a := by
  refine row_hs ha fun i => ?_
  rw [rowField,rms_smul]
  exact mul_le_mul_of_nonneg_left (hv i) (norm_nonneg _)

theorem pair_rowField {m x : X → ℂ} {V : Pair X} {t a s : ℝ}
    (ht : 0 ≤ t) (ha : 0 ≤ a) (hm : ∀ i, ‖m i‖ ≤ t)
    (ho : ∀ i, ∑ j, conj (V i j) * m j = 0)
    (hv : ∀ i, rms (V i) ≤ a) (hs : ∀ i, size (V i) ≤ s) :
    PairBounds m (rowField x V) (rms x * a) (size x * (t*a)) (size x * s) := by
  refine ⟨hs_rowField ha hv,?_,?_,?_⟩
  · have he : contract (rowField x V) m = 0 := by
      funext i
      simp [contract,rowField,mul_assoc,←mul_sum,ho]
    rw [he,show rms (0 : X → ℂ) = 0 by simp [rms,weight]]
    exact mul_nonneg (size_nonneg _) (by positivity)
  · have he : contract (tr (rowField x V)) m = ∑ j, (conj (x j) * m j) • conj (V j) := by
      funext i
      rw [Finset.sum_apply]
      simp only [contract,tr,rowField,Pi.smul_apply,smul_eq_mul,map_mul]
      exact sum_congr rfl fun j _ => by
        change conj (x j) * conj (V j i) * m j = (conj (x j) * m j) * conj (V j i)
        ring
    rw [he,size,sum_mul]
    refine (rms_sum_le _).trans (sum_le_sum fun i _ => ?_)
    rw [rms_smul,norm_mul,Complex.norm_conj,rms_conj,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hm i) (hv i) (rms_nonneg _) ht) (norm_nonneg _)
  · rw [mass₂,size,sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [rowField,size_smul]
    exact mul_le_mul_of_nonneg_left (hs i) (norm_nonneg _)

/-- A single weighted permutation, used to decompose the local bond. -/
def strand (x : X → ℂ) (e : X ≃ X) : Pair X :=
  fun i j => if e i = j then x i else 0

omit [Fintype X] in
theorem strand_tr (x : X → ℂ) (e : X ≃ X) :
    tr (strand x e) = strand (fun i => x (e.symm i)) e.symm := by
  funext i j
  simp only [tr,strand,←e.eq_symm_apply]
  by_cases h : e j = i
  · subst i; simp
  · have h' : e.symm i ≠ j := fun h' => h (e.eq_symm_apply.mp h'.symm)
    simp [h',Ne.symm h']

theorem strand_contraction {m x : X → ℂ} (e : X ≃ X)
    {t : ℝ} (ht : 0 ≤ t) (hm : ∀ i, ‖m i‖ ≤ t) :
    rms (contract (strand x e) m) ≤ rms x * t := by
  apply rms_le_rows ht
  intro i
  simp [contract,strand,apply_ite (conj : ℂ → ℂ),ite_mul]
  exact mul_le_mul_of_nonneg_left (hm _) (norm_nonneg _)

theorem pair_strand {m x : X → ℂ} (e : X ≃ X)
    {t : ℝ} (ht : 0 ≤ t) (hm : ∀ i, ‖m i‖ ≤ t) :
    PairBounds m (strand x e) (rms x) (rms x * t) (size x) := by
  refine ⟨?_,strand_contraction e ht hm,?_,?_⟩
  · simp [hsNorm,rms,weight,strand,apply_ite norm,ite_pow]
  · rw [strand_tr]
    exact (strand_contraction _ ht hm).trans_eq (by rw [rms_equiv])
  · simp [mass₂,size,strand,apply_ite norm]

section Bond
variable {L : ℕ}

def bond (m f y : Site L → ℂ) : Pair (Site L) :=
  fun j k => m j * f (k-j) * y k

omit [Fintype X] in
theorem bond_expand [NeZero L] (m f y : Site L → ℂ) :
    bond m f y = ∑ d, f d • strand (fun i => y (i+d) * m i) (Equiv.addRight d) := by
  funext j k
  rw [Finset.sum_apply,Finset.sum_apply,sum_eq_single (k-j)]
  · simp [bond,strand]
    ring
  · intro d _ hd
    have he : j+d ≠ k := fun h => hd (by rw [←h]; abel)
    simp [strand,he]
  · simp

theorem pair_bond [NeZero L] {m f y : Site L → ℂ} {t : ℝ}
    (ht : 0 ≤ t) (hm : ∀ i, ‖m i‖ ≤ t) :
    PairBounds m (bond m f y) (size f * (rms y*t)) (size f * (rms y*t*t))
      (size f * (size y*t)) := by
  let z (d i : Site L) := y (i+d) * m i
  have hr (d : Site L) : rms (z d) ≤ rms y * t :=
    (rms_mul (f := fun i => y (i+d)) ht hm).trans_eq
      (by rw [show rms (fun i => y (i+d)) = rms y from rms_equiv _ (Equiv.addRight d)])
  have hs (d : Site L) : size (z d) ≤ size y * t :=
    (size_mul' (f := fun i => y (i+d)) hm).trans_eq
      (by rw [show size (fun i => y (i+d)) = size y from size_equiv _ (Equiv.addRight d)])
  have h (d : Site L) := ((pair_strand (x := z d) (Equiv.addRight d) ht hm).mono
    (hr d) (mul_le_mul_of_nonneg_right (hr d) ht) (hs d)).smul (f d)
  rw [bond_expand,size,sum_mul,sum_mul,sum_mul]
  exact PairBounds.finSum (fun d _ => h d)

end Bond

end HC
end Moat
