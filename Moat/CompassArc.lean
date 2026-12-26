module

public import Moat.CompassRound

/-! # Refining a coarse transverse witness at a fixed total momentum
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Compass

open Moat.Chords Moat.Atlas Moat.Shear Moat.Slant
variable {L : ℕ} [NeZero L] {k l q z P : Site L} {o : Bool}
  {u v a b c₀ t x y R α η σ r D e : ℝ}

theorem locate (hα : 0 < α) (hR : 0 ≤ R) (hR' : R ≤ 1)
    (ht : 8*t ≤ α*R) (hg : 2*step L ≤ R)
    (h₁ : |Chords.c (turn o k).1| ≤ 1/4) (h₂ : jac o k ≤ α/4)
    (h₃ : α ≤ jac o l) (hk : height k ≤ t) (hl : height l ≤ 3*t) :
    ∃ i j, i+j=k+l ∧ gap i k ≤ 8*R ∧ gap j l ≤ 8*R ∧
      height i ≤ 8*R^2+4*step L ∧ height j ≤ 8*R^2+4*step L := by
  obtain ⟨x,y,hx,hy,hu,hv⟩ := solve (k:=turn o k) (l:=turn o l) hα hR ht h₁ h₂ h₃
    (by rwa [turn_height]) (by rwa [turn_height])
  obtain ⟨z,h₄,h₅,h₆,h₇⟩ := reach hx hy hR' hg hu hv
  have inv (v : Site L) : turn o (turn o v) = v := by cases o <;> rfl
  refine ⟨turn o (turn o k+z),turn o (turn o l-z),?_,?_,?_,?_,?_⟩
  · rw [←turn_add,show turn o k+z+(turn o l-z) = turn o (k+l) by rw [turn_add];abel,inv]
  · simpa only [inv] using (show gap (turn o (turn o k+z)) (turn o (turn o k)) ≤ 8*R
      by rwa [turn_gap])
  · simpa only [inv] using (show gap (turn o (turn o l-z)) (turn o (turn o l)) ≤ 8*R
      by rwa [turn_gap])
  · rwa [turn_height]
  rwa [turn_height]

theorem arc (hα : 0 < α) (hR : 0 ≤ R) (hR' : R ≤ 1)
    (ht : 8*t ≤ α*R) (hg : 2*step L ≤ R)
    (hη : 0 < η) (hη' : η ≤ α) (hη'' : η ≤ 1)
    (hr : 32*R ≤ η) (hs : 8*R^2+4*step L ≤ η*σ)
    (hk : height k ≤ t) (hl : height l ≤ t) (hp : gap P (k+l) ≤ t)
    (h₁ : |Chords.c (turn o k).1| ≤ η/4) (h₂ : jac o k ≤ η/4)
    (h₃ : 2*α ≤ jac o l) :
    ∃ i j, i+j=P ∧ Arc α η σ o P i j ∧ gap i k ≤ 8*R ∧
      gap j l ≤ 10*R ∧ jac o l ≤ jac o j + η := by
  have ha : α ≤ 1 := by linarith only [hα,h₃,show jac o l ≤ 1 from s_range _]
  have hu : t ≤ R := by linarith only [ht,mul_le_of_le_one_left hR ha,hR]
  have hy : gap (P-k) l ≤ 2*t := by
    have he := gap_shift P (k+l) (-k)
    rw [show k+l+ -k = l by abel,←sub_eq_add_neg] at he
    linarith only [he,hp]
  have hv : α ≤ jac o (P-k) := by
    linarith only [h₃,(perturb o (P-k) l).1,gap_comm l (P-k),hy,hu,hr,hη',hα]
  have hw : height (P-k) ≤ 3*t := by linarith only [change_g (P-k) l,hy,hl]
  obtain ⟨i,j,hij,hi,hj,hi',hj'⟩ := locate hα hR hR' ht hg
    (by linarith : |Chords.c (turn o k).1| ≤ 1/4)
    (by linarith : jac o k ≤ α/4) hv hk hw
  rw [show k+(P-k) = P by abel] at hij
  have hd : gap j l ≤ 10*R := by linarith only [gap_tri j (P-k) l,hj,hy,hu]
  have he₀ : jac o l ≤ jac o j + η := by
    linarith only [(perturb o j l).1,gap_comm l j,hd,hr,hR]
  refine ⟨i,j,hij,⟨hi'.trans hs,hj'.trans hs,?_,?_,?_,?_⟩,hi,hd,he₀⟩
  · rw [hij,gap_zero]
    exact (height_nonneg _).trans (hi'.trans hs)
  · linarith only [(perturb o k i).1,h₂,hi,hr,hR]
  · linarith only [(perturb o k i).2,h₁,hi,hr,hR]
  linarith only [he₀,h₃,hη']

end Compass
end Moat
