module

public import Moat.BriarGate

/-! # Local difference bounds for the Fourier coefficient of a contact
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Briar
open Moat.Chords Moat.Skein Moat.Tray Moat.Atlas
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J] {n : ℕ}
    {σ t d w R e B C D α u θ : ℝ}
    {k p q : Site L} {x y : Index L}
    {S : Finset (Site L)}
local notation "𝑽" => volume L

variable {κ ν τ : Index L → Site L}
    {f h : Site L → ℝ} {A : Site L → J → ℝ} {m : Site L → Site L → ℝ}
local notation "𝒮" => (fun x : Index L => PairLog.sumSq (last x) (kp x) (kq x))
local notation "𝛅" => (4*(n:ℝ)*step L)


def row (f h : Site L → ℝ) (A : Site L → J → ℝ) (P q : Site L) (j : J) :=
  f P * (h q * A (P+q) j)

def rail (m : Site L → Site L → ℝ) (f h : Site L → ℝ) (A : Site L → J → ℝ)
    (κ ν τ : Index L → Site L) (x : Index L) :=
  Flux.rail m (row f h A) (κ x) (ν x) (τ x)

def hit (n : ℕ) (S : Finset (Site L)) (m : Site L → Site L → ℝ) :=
  ∀ k p i j, m k p ≠ 0 → gap i k ≤ 4*n*step L → gap j p ≤ 4*n*step L → i ∈ S ∨ j ∈ S

def amount (n : ℕ) (B C D : ℝ) := 4^n*(B*(4^n*(C*(4^n*((1:ℝ)*D)))))

local notation "𝑴" => rail m f h A κ ν τ

omit [NeZero L] [Fintype J] in
theorem live (hv : rail m f h A κ ν τ y ≠ 0) :
    m (κ y) (ν y) ≠ 0 ∧ f (κ y+ν y) ≠ 0 ∧ h (τ y) ≠ 0 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
  simp only [rail,Flux.rail,row,Pi.zero_apply] at hj
  exact ⟨left_ne_zero_of_mul hj,left_ne_zero_of_mul (right_ne_zero_of_mul hj),
    left_ne_zero_of_mul (right_ne_zero_of_mul (right_ne_zero_of_mul hj))⟩

omit [Fintype J] in
theorem near (hk : Path κ) (hp : Path ν) (hP : Path (fun z => κ z+ν z))
    (hm : hit n S m) (hf : ∀ P, f P ≠ 0 → gap P 0+𝛅 ≤ R)
    (hy : Reach n x y) (hv : 𝑴 y ≠ 0) : gate R S (κ x) (ν x) := by
  obtain ⟨h₁,h₂,_⟩ := live hv
  refine ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,hm _ _ _ _ h₁ (spread hk hy) (spread hp hy)⟩
  have hx := spread hP hy
  exact (gap_tri _ (κ y+ν y) _).trans ((add_le_add_left hx _).trans
    (by rw [add_comm]; exact hf _ h₂))

theorem smooth (hk : Path κ) (hp : Path ν) (hq : Path τ) (hP : Path (fun z => κ z+ν z))
    (hz : ∀ z, κ z+ν z+τ z = kt z)
    (hm : SoftPair d B n m) (hf : Soft d C n f) (hh : Soft d 1 n h)
    (hA : Coeff d D n A) (x : Index L) :
    At d (Ball (Briar.amount n B C D)) n 𝑴 x := by
  have ht : Path (fun z => κ z+ν z+τ z) := (funext hz).symm ▸ (paths L).1
  exact (hm κ ν hk hp x).factor ((hf _ hP x).factor ((hh _ hq x).factor (hA _ ht x)))

end Briar
end Moat
