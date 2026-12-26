module

public import Moat.LensTransfer
public import Moat.VectorShift

/-! # Only the second leg needs angular cells
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Lens
open Moat.Localized Moat.Spectral Moat.Dual
variable {L : ℕ} [NeZero L] {I J H : Type} [Fintype I] [Fintype J] [Fintype H]
    {Z B : Finset (Site L)} {A D : ℝ}
    {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]


variable {S R : Finset (Site L)} {g : J → Site L → ℝ} {m : Site L → J}
    {U : Site L → I → ℝ} {T : Family L Unit I} {ψ : Wave (Site L)}
    {d : Site L → ℝ} {a b : ℝ}

def cell (m : Site L → J) (R : Finset (Site L)) (j : J) :=
  R.filter fun q => m q = j

def band (m : Site L → J) (R : Finset (Site L)) (j : J) :=
  cut (cell m R j) fun _ => 1

def select (U : Site L → I → ℝ) (C : Site L → Finset J) (p : Site L) (j : J) (i : I) :=
  if j ∈ C p then U p i else 0

def amount (ψ : Wave (Site L)) (R : Finset (Site L)) (d : Site L → ℝ) :=
  ∑ q ∈ R, d q*‖mode q ψ‖^2

def raw (U : Site L → I → ℝ) : VectorMask L Unit I := fun _ i k q => U (k+q) i

omit [NeZero L] [Fintype J] in
theorem band_eq (m : Site L → J) (R : Finset (Site L)) (j : J) (q : Site L) :
    band m R j q = if q ∈ R ∧ m q = j then 1 else 0 := by
  simp [band,cell,cut]

theorem rows (h : ∀ j, ((cell m R j).card:ℝ) ≤ a * volume L) (x : Site L) :
    RowBound (packets (band m R) x) a := by
  refine packet_rows _ (fun j => le_trans ?_ (h j)) x
  have he (q : Site L) : ∑ i, |band m R i q| ≤ 1 := by
    by_cases hq : q ∈ R <;> simp [band_eq,hq,apply_ite (abs : ℝ → ℝ)]
  refine (sum_le_sum fun q _ => mul_le_of_le_one_right (abs_nonneg _) (he q)).trans_eq ?_
  simp [band,cut,apply_ite (abs : ℝ → ℝ)]

theorem band_price (m : Site L → J) (R : Finset (Site L)) (d : Site L → ℝ)
    (ψ : Wave (Site L)) :
    ∑ j, price ψ (band m R j) d = amount ψ R d := by
  have hx : amount ψ R d = ∑ q, if q ∈ R then d q * ‖mode q ψ‖^2 else 0 := by
    rw [←sum_filter]
    simp [amount]
  rw [hx]
  unfold price
  rw [sum_comm]
  simp only [band_eq]
  refine sum_congr rfl fun q _ => ?_
  by_cases hq : q ∈ R <;> simp [hq]

omit [NeZero L] in
theorem selected {C : Site L → Finset J}
    (hh : ∀ p, (C p).card * ∑ i, (U p i)^2 ≤ A) :
    span (select U C) A := by
  intro p
  rw [←sum_subset (subset_univ (C p)) (by
    intro j _ hj
    simp [select,hj])]
  refine le_trans (sum_le_sum (g:=fun _ => ∑ i, (U p i)^2) fun j hj => ?_) ((le_of_eq ?_).trans (hh p))
  · exact le_of_eq (show (∑ i, (select U C p j i)^2) = ∑ i, (U p i)^2 by simp [select,hj])
  rw [sum_const,nsmul_eq_mul]

def one (S : Finset (Site L)) := cut S fun _ => 1

theorem whole_mass (ψ : Wave (Site L)) (S : Finset (Site L)) :
    Spectral.mass ψ (one S) = occ ψ S := by
  simp [Spectral.mass,one,cut,occ,ite_pow,ite_mul]

theorem line_eq (ψ : Wave (Site L)) (T : Family L Unit J) (m : Site L → J)
    (S R : Finset (Site L)) :
    line T ψ (one S) (band m R) =
      ∑ k ∈ S, ∑ q ∈ R, Spectral.atom ψ (fun x => T x () (m q)) k q := by
  simp only [line,bill,rank,one,cut,band_eq]
  rw [sum_comm]
  conv => lhs;arg 2;ext k;rw [sum_comm]
  have h (k q : Site L) : (∑ j, (if k ∈ S then (1:ℝ) else 0) *
      (if q ∈ R ∧ m q = j then 1 else 0) * Spectral.atom ψ (fun x => T x () j) k q) =
      if k ∈ S then (if q ∈ R then Spectral.atom ψ (fun x => T x () (m q)) k q else 0)
      else 0 := by
    by_cases hk : k ∈ S <;> by_cases hq : q ∈ R <;> simp [hk,hq,ite_mul]
  simp_rw [h]
  rw [←sum_subset (subset_univ S) (by intro k _ hk; simp [hk])]
  exact sum_congr rfl fun k hk => by simp [hk]

omit [NeZero L] [Fintype I] [Fintype J] in
theorem read {C : Site L → Finset J}
    (hh : ∀ k ∈ S, ∀ q ∈ R, ∀ z ∈ Z, ∀ i,
      U (k+q+z) i ≠ 0 → m q ∈ C (k+q+z)) {k q : Site L} (hk : k ∈ S) (hq : q ∈ R) (i : I) :
    blur Z (select U C) (k+q) (m q) i = smear Z (raw U) () i k q := by
  rw [blur,smear_value]
  congr 1
  refine sum_congr rfl fun z hz => ?_
  rw [select,raw,add_right_comm k z q]
  split
  · rfl
  rename_i h
  exact (not_ne_iff.mp (fun he => h (hh k hk q hq z hz i he))).symm

theorem recovered {C : Site L → Finset J}
    (hh : ∀ k ∈ S, ∀ q ∈ R, ∀ z ∈ Z, ∀ i,
      U (k+q+z) i ≠ 0 → m q ∈ C (k+q+z)) (ψ : Wave (Site L)) (T : Family L Unit I) :
    line (acted (blur Z (select U C)) T) ψ (one S) (band m R) =
      rect (bundle ψ T (smear Z (raw U))) S R := by
  rw [line_eq,rect]
  refine sum_congr rfl fun k hk => sum_congr rfl fun q hq => ?_
  simp only [acted_atom,read hh hk hq,bundle,Fintype.sum_unique]

theorem cell_bound (hz : 0 < (Z.card:ℝ)) (hm : Free T) (hu : ‖ψ‖ = 1)
    {C : Site L → Finset J}
    (hh : ∀ k ∈ S, ∀ q ∈ R, ∀ z ∈ Z, ∀ i,
      U (k+q+z) i ≠ 0 → m q ∈ C (k+q+z))
    (ha : ∀ p, (C p).card * ∑ i, (U p i)^2 ≤ A)
    (hc : ∀ j, cover Z (band m R j) d D)
    (hsize : ∀ j, ((cell m R j).card:ℝ) ≤ a) (hp : 0 ≤ a) :
    (rect (bundle ψ T (smear Z (raw U))) S R)^2 ≤
      occ ψ S * (A*(2*a + D*amount ψ R d)) := by
  have hv := volume_pos L
  have hr (j : J) : ((cell m R j).card:ℝ) ≤ a/volume L * volume L := by
    rw [div_mul_cancel₀ _ hv.ne']
    exact hsize j
  have he := shifted_bound hz (selected ha) hm hu (one S) hc (by positivity) (rows hr)
  rw [recovered hh,band_price,whole_mass] at he
  refine he.trans_eq ?_
  field_simp

end Lens
end Moat
