module

public import Moat.FacetLift

/-! # Disjoint assignments of panel pairs to neighboring groups or to the far part
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Facet

open Moat.Chords Moat.Side Moat.Window Moat.Spectral Moat.Localized Moat.Dual
variable {L : ℕ} [NeZero L] {k l q P : Site L} {t σ d u v D p : ℝ}
variable {N : ℕ} {ψ : Wave (Site L)} {rep : Repulsion} {Z Y S T R B : Finset (Site L)}
    {a b e r h : ℝ}
local notation "𝑉" => volume L
variable {M : Family L (CenterIndex d) (CenterIndex d)}
variable {w : ℝ} {i j : CenterIndex d} {k' l' : Site L}

def groups (p : ℝ) := range (⌊2/p⌋₊+1)
def bin (p : ℝ) (i : CenterIndex d) := ⌊(point i+1)/p⌋₊
def loc (p : ℝ) (g : ℕ) := g*p-1

def far (p : ℝ) (i j : CenterIndex d) := p < |point i-point j|
def near (p : ℝ) (g : ℕ) (i j : CenterIndex d) :=
  |point i-point j| ≤ p ∧ bin p i = g

theorem group_count (hp : 0 < p) (hp' : p ≤ 1) : ((groups p).card:ℝ) ≤ 3/p := by
  rw [groups,card_range,Nat.cast_add,Nat.cast_one]
  linarith only [Nat.floor_le (by positivity : 0 ≤ 2/p),
    show 1 ≤ 1/p from (le_div_iff₀ hp).mpr (by linarith),show 2/p+1/p=3/p by ring]

theorem assigned (hp : 0 < p) (i : CenterIndex d) : bin p i ∈ groups p := by
  exact mem_range.mpr (Nat.lt_succ_of_le
    (Nat.floor_mono (div_le_div_of_nonneg_right (by linarith [abs_le.mp (good i).2]) hp.le)))

theorem place (hp : 0 < p) {g : ℕ} (h : near p g i j) :
    |loc p g| ≤ 9/10+p ∧ |point i-loc p g| ≤ 2*p ∧ |point j-loc p g| ≤ 2*p := by
  rw [←h.2]
  have ha : 0 ≤ point i+1 := by linarith [abs_le.mp (good i).2]
  have he : (bin p i:ℝ)*p ≤ point i+1 := (le_div_iff₀ hp).mp (Nat.floor_le (by positivity))
  have hh : point i+1 < ((bin p i:ℝ)+1)*p := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
  unfold loc
  simp only [abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [abs_le.mp h.1,abs_le.mp (good i).2,he,hh,hp]

def part (L : ℕ) [NeZero L] (σ p b : ℝ) (g : ℕ) := region L σ p b (loc p g)

theorem overlap (hp : 0 < p) (σ b : ℝ) (k : Site L) :
    ((groups p).filter fun g => k ∈ part L σ p b g).card ≤ 41 := by
  let A := (groups p).filter fun g => k ∈ part L σ p b g
  have he (j : ℕ) (hj : j ∈ A) : |s k.2 - loc p j| ≤ 20*p :=
    (mem_filter.mp (mem_filter.mp hj).2).2.2.2
  change A.card ≤ _
  rcases A.eq_empty_or_nonempty with h|h
  · simp [h]
  let i := A.min' h
  have hi : i ∈ A := min'_mem _ _
  have hs : A ⊆ Icc i (i+40) := by
    intro j hj
    refine mem_Icc.mpr ⟨min'_le _ _ hj,?_⟩
    have hm := abs_le.mp (he j hj)
    have hn := abs_le.mp (he i hi)
    unfold loc at hm hn
    have hh : (j:ℝ) ≤ i+40 := by
      apply le_of_mul_le_mul_right _ hp
      linarith
    exact_mod_cast hh
  exact (card_le_card hs).trans (by rw [Nat.card_Icc];omega)

end Facet
end Moat
