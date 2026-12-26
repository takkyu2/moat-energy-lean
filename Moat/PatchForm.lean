module

public import Moat.PatchPair

/-! # Symmetric products meet the two-leg extension and cell hypotheses
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Patchwork
open Moat.Chords Moat.Shear Moat.Fringe
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}
open Moat.Spectral Moat.Dual Moat.Localized Moat.Cloud
variable {I : Type} [Fintype I] {P Q X Y E h D : ℝ} {z : Site L}
    {f : I → Site L → ℝ} {g : J → Site L → ℝ}
    {N : ℕ} {σ : Repulsion} {ψ : Wave (Site L)} {S R : Finset (Site L)}
variable {u : Bool → I → Site L → ℝ} {w : Bool → J → Site L → ℝ}
    {M : Family L Unit (Bool × I × J)}
variable (hu : ∀ o, Packet d r X P B (u o)) (hw : ∀ o, Packet d r Y Q B (w o))
include hu hw

def slope (d X Y : ℝ) := 8192*X*Y/d

omit [NeZero L] in
theorem initial (k q v l : Site L) (o : Bool) (i : I) (j : J) :
    |u o i k*w o j q - u o i v*w o j l| ≤ X*Y/d*(gap k v + gap q l) := by
  have hx := (hu o).amplitude
  have hy := (hw o).amplitude
  have hd := (hu o).scale
  have h₁ := (hu o).regular i
  have h₂ := (hw o).regular j
  rw [show u o i k*w o j q - u o i v*w o j l =
    (u o i k-u o i v)*w o j q + u o i v*(w o j q-w o j l) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  refine (add_le_add
    (mul_le_mul (h₁.lip k v trivial trivial) (h₂.size q trivial) (abs_nonneg _)
      (div_nonneg (mul_nonneg hx.le (gap_nonneg ..)) hd.le))
    (mul_le_mul (h₁.size v trivial) (h₂.lip q l trivial trivial) (abs_nonneg _) hx.le)).trans_eq ?_
  ring

omit [NeZero L] in
theorem slope_pos : 0 < slope d X Y := by
  have := (hu false).scale
  have := (hu false).amplitude
  have := (hw false).amplitude
  unfold slope
  positivity

omit [NeZero L] in
theorem crowded (k q : Site L) :
    Sparse (4*P*Q) (couple u w k q) := by
  rw [show 4*P*Q = 2*P*Q+2*P*Q by ring]
  exact (sparse_cross (x:=fun o i => u o i k) (y:=fun o j => w o j q)
      (fun o => (hu o).thin k) (fun o => (hw o).thin q)).sum
    (sparse_cross (x:=fun o i => u o i q) (y:=fun o j => w o j k)
      (fun o => (hu o).thin q) (fun o => (hw o).thin k))

omit [NeZero L] in
theorem paired (he : Ends α η A u w) : Data α η A (slope d X Y) d (couple u w) := by
  have hd := (hu false).scale
  have hx := (hu false).amplitude
  have hy := (hw false).amplitude
  refine ⟨he.pos,(slope_pos hu hw).le,?_,couple_swap u w,?_,fun _ _ => he.live⟩
  · rintro k q ⟨o,i,j⟩
    have hh (k l) : 0 ≤ u o i k*w o j l ∧ u o i k*w o j l ≤ X*Y :=
      ⟨mul_nonneg ((hu o).pos ..) ((hw o).pos ..),
        mul_le_mul (le_trans (le_abs_self _) (((hu o).regular i).size k trivial))
          (le_trans (le_abs_self _) (((hw o).regular j).size l trivial)) ((hw o).pos ..) hx.le⟩
    refine ⟨add_nonneg (hh k q).1 (hh q k).1,(add_le_add (hh k q).2 (hh q k).2).trans ?_⟩
    rw [slope,div_mul_cancel₀ _ hd.ne']
    linarith only [mul_pos hx hy]
  rintro k q v l ⟨o,i,j⟩
  simp only [couple,add_sub_add_comm]
  refine (abs_add_le ..).trans ((add_le_add (initial hu hw k q v l o i j)
    (initial hu hw q k l v o i j)).trans ?_)
  rw [add_comm (gap q l),←add_mul]
  apply mul_le_mul_of_nonneg_right _ (add_nonneg (gap_nonneg ..) (gap_nonneg ..))
  rw [slope,←add_div]
  apply div_le_div_of_nonneg_right _ hd.le
  linarith only [mul_pos hx hy]

theorem smooth_pair (p : Site L) (a : Bool × I × J) :
    Jet.Smooth d (slope d X Y*d) (fun _ => True) (fun q => couple u w (p-q) q a) := by
  obtain ⟨o,i,j⟩ := a
  have hd := (hu o).scale
  have hf := (hu o).regular i
  have hg := (hw o).regular j
  have ha := (hf.flip hd p).mul hg hd
  have hb := hf.mul (hg.flip hd p) hd
  rw [show slope d X Y*d = 1024*(4*X)*Y + 1024*X*(4*Y) by
    rw [slope,div_mul_cancel₀ _ hd.ne']; ring]
  exact ha.add hb

def budget (α B : ℝ) := 10^6 * Fringe.factor α * B

omit [NeZero L] in
theorem fixed_cost (α : ℝ) :
    weight α (slope d X Y) (4*P*Q) ≤ (budget α B/d)^2 := by
  have ha := hu false
  have hb := hw false
  have hp := ha.count
  have hq := hb.count
  have hr := ha.nonneg
  have he := mul_le_mul ha.cost hb.cost (by positivity) hr
  have hi : 32*(8192:ℝ)^2 * (P*X^2 * (Q*Y^2)) ≤ (10^6)^2*(B*B) :=
    mul_le_mul (by norm_num) he (by positivity) (by norm_num)
  unfold weight slope budget
  convert mul_le_mul_of_nonneg_right hi (sq_nonneg (Fringe.factor α/d)) using 1 <;> ring

end Patchwork
end Moat
