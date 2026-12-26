module

public import Moat.ScatterWindow

/-! # An affine transverse coordinate for each horizontal scattering shift
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Scatter
open Moat.Atlas Moat.Weave
variable {B : ℕ} [NeZero B] {p k : Site B} {i j : ZMod B}
    {r K δ C ε U h D x y a b u : ℝ}

namespace Range
variable (s : Range B r K δ C ε U h D)
include s

def pivot (p : Site B) (i : ZMod B) (u : ℝ) :=
  base p i / sin (node p.2) + (-|node i| / sin (node p.2))*u

omit [NeZero B] in
theorem sine_ne (hp : Low δ U p) : sin (node p.2) ≠ 0 :=
  abs_pos.mp (s.axis.trans_le hp.1)

omit [NeZero B] in
theorem pivot_mul (hp : Low δ U p) (i : ZMod B) (u : ℝ) :
    sin (node p.2) * pivot p i u = base p i - |node i| *u := by
  have := s.sine_ne hp
  unfold pivot
  field_simp
  ring

theorem pivot_le (hp : Low δ U p) (hi : h ≤ |node i|) (hu : u ∈ Atlas.cut K) :
    |pivot p i u| + |node i| ≤ C*|node i| := by
  have hj : δ ≤ |sin (node p.2)| := hp.1
  have hw : K + 4 ≤ C*δ := s.wide
  have ht := s.base_le hp hi
  have hx : |u| ≤ K := hu.1
  have hk : δ*|pivot p i u| ≤ (K+2)*|node i| := by
    refine (mul_le_mul_of_nonneg_right hj (abs_nonneg _)).trans ?_
    rw [←abs_mul,s.pivot_mul hp]
    refine (abs_sub ..).trans ?_
    rw [abs_mul,abs_abs]
    linarith only [ht,mul_le_mul_of_nonneg_left hx (abs_nonneg (node i))]
  apply le_of_mul_le_mul_left _ s.axis
  linarith only [hk,mul_le_mul_of_nonneg_right s.axis' (abs_nonneg (node i)),
    mul_le_mul_of_nonneg_right hw (abs_nonneg (node i)),abs_nonneg (node i)]

theorem pivot_mem (hp : Low δ U p) (hi : h ≤ |node i|) (hi' : |node i| ≤ D)
    (hu : u ∈ Atlas.cut K) : pivot p i u ∈ Set.Ico (-π) π := by
  have he := (s.pivot_le hp hi hu).trans (s.strip hi')
  have hx : |pivot p i u| ≤ 1/4 := by linarith [s.axis',abs_nonneg (node i)]
  exact ⟨by linarith [(abs_le.mp hx).1,two_le_pi],by linarith [(abs_le.mp hx).2,two_le_pi]⟩

theorem pivot_node (hp : Low δ U p) (hi : h ≤ |node i|)
    (hu : u ∈ Atlas.cut K) (hj : |node j - pivot p i u| ≤ step B) : |node j| ≤ C*|node i| := by
  linarith only [abs_sub_abs_le_abs_sub (node j) (pivot p i u),hj,s.pivot_le hp hi hu,
    s.mesh_le hi,mul_le_mul_of_nonneg_right s.tol' (abs_nonneg (node i)),abs_nonneg (node i)]

theorem vertical_error (hp : Low δ U p) (hi : h ≤ |node i|) (hi' : |node i| ≤ D)
    (hu : u ∈ Atlas.cut K) (hj : |node j - pivot p i u| ≤ step B) :
    |Duet.band (other p i j) - |node i| *u| ≤ ε*|node i| := by
  have hy := s.pivot_node hp hi hu hj
  have h₁ := (cos_taylor (node p.2) (node j)).trans (s.square hi' hy)
  have h₂ : |sin (node p.2)*(node j-pivot p i u)| ≤ ε*|node i|/2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)).trans
      (hj.trans (s.mesh_le hi))
  rw [other_band s.even,show base p i + (cos (node p.2 + node j) - cos (node p.2)) - |node i| *u =
      (cos (node p.2 + node j) - cos (node p.2) + sin (node p.2)*node j) -
      sin (node p.2)*(node j-pivot p i u) by rw [mul_sub,s.pivot_mul hp];ring]
  exact (abs_sub ..).trans ((add_le_add h₁ h₂).trans_eq (by ring))

theorem vertical_high (hp : Low δ U p) (hi : h ≤ |node i|) (hi' : |node i| ≤ D)
    (hu : u ∈ Atlas.cut K) (hj : |node j - pivot p i u| ≤ step B) :
    U < |Duet.band (other p i j)| := by
  have hk : 1 ≤ K*|u| := hu.2
  have ht : 3*ε ≤ |u| := by
    apply le_of_mul_le_mul_left _ (show 0 < K by linarith [s.cut])
    linarith only [hk,s.trim]
  have he := (abs_sub_abs_le_abs_sub (|node i| *u) (Duet.band (other p i j)))
  rw [abs_sub_comm,abs_mul,abs_abs] at he
  linarith only [he,s.vertical_error hp hi hi' hu hj,s.low_le hi,
    mul_le_mul_of_nonneg_left ht (abs_nonneg (node i)),s.thick]

end Range
end Scatter
end Moat
