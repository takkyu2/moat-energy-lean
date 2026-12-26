module

public import Moat.LinenRaise
public import Moat.LinenShift

/-! # The four-leg transfer as an average of fixed-displacement creation tests
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Linen
open Moat.Chords Moat.Spectral Moat.Pane Moat.Axial
variable {L : ℕ} [NeZero L] {x y z k m l v u q t : Site L} {r a d : ℝ}
    {Z W : Finset (Site L)}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
local notation "𝑲" => Site L
local notation "𝑱" => Axial.Label L
set_option maxHeartbeats 900000

open Moat.Mirror
variable {I J M : Type} [Fintype I] [Fintype J] [Fintype M]
    {i : I} {f g μ : Site L → ℝ} {P : J → Site L → ℝ}
local notation "𝑿" => Wave (Space I (Site L))

def returned (r : ℝ) (i : I) (f : 𝑲 → ℝ) (P : J → 𝑲 → ℝ)
    (U : 𝑲 → J → 𝑿) (z x : 𝑲) :=
  ∑ j, raise (Receiver.port r i (take f P z) x j) (U x j)

theorem fixed (r : ℝ) (i : I) (f : 𝑲 → ℝ) (P : J → 𝑲 → ℝ)
    (U : 𝑲 → J → 𝑿) (z K : 𝑲) :
    (2:ℂ) • fourier (returned r i f P U z) K =
      ((2/(L:ℝ):ℝ):ℂ) • ∑ l, (f l:ℂ) •
        raise (unitLeg r i l)
          (∑ j, (P j (l+z):ℂ) • fourier (fun x => U x j) (K+l)) := by
  have h₁ : fourier (returned r i f P U z) K =
      ∑ j, fourier (fun x => raise (Receiver.port r i (take f P z) x j) (U x j)) K := by
    simp only [returned,fourier,smul_sum]
    exact sum_comm
  rw [h₁,smul_sum]
  simp only [Receiver.port,frequency,smul_sum,map_sum,map_smul]
  rw [sum_comm]
  exact sum_congr rfl fun l _ => sum_congr rfl fun j _ => by
    simp only [take,Complex.ofReal_mul,smul_smul]

theorem single (r : ℝ) (i : I) (f μ : 𝑲 → ℝ) (P : J → 𝑲 → ℝ)
    (U : 𝑲 → J → 𝑿) (q K : 𝑲) :
    ((2/(L:ℝ):ℝ):ℂ) • (∑ l, (f l:ℂ) •
      raise (unitLeg r i l) (combine μ P U (l+q) (K+l))) =
    ∑ z, (μ (q-z):ℂ) • (2:ℂ) • fourier (returned r i f P U z) K := by
  have he (l : 𝑲) :
      combine μ P U (l+q) (K+l) = ∑ z, (μ (q-z):ℂ) •
          ∑ j, (P j (l+z):ℂ) • fourier (fun x => U x j) (K+l) := by
    simp only [combine,shifted,Complex.ofReal_sum,Complex.ofReal_mul,sum_smul,
      smul_sum,smul_smul]
    exact sum_comm
  simp only [he,fixed,map_sum,map_smul,smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => sum_congr rfl fun l _ => by
    simp only [smul_smul,mul_left_comm,mul_assoc,mul_comm]

def image (r : ℝ) (i : I) (f μ : 𝑲 → ℝ) (P : J → 𝑲 → ℝ)
    (b : 𝑲 → 𝑲 → M → ℂ) (U : 𝑲 → M → J → 𝑿) (k u v : 𝑲) :=
  ∑ m, b k u m • ∑ z, (μ (u+v-z):ℂ) • (2:ℂ) •
    fourier (returned r i f P (fun x => U x m) z) (k+u+v)

theorem move (r : ℝ) (i : I) (f μ : 𝑲 → ℝ) (P : J → 𝑲 → ℝ)
    (b : 𝑲 → 𝑲 → M → ℂ) (U : 𝑲 → M → J → 𝑿) :
    Ginkgo.transport r i f (output μ P b U) = image r i f μ P b U := by
  funext k u v
  have h₁ (l : 𝑲) : l+v+u = l+(u+v) := by abel
  have h₂ (l : 𝑲) : k+u+(l+v) = k+u+v+l := by abel
  simp only [Ginkgo.transport,output,image,h₁,h₂,←single,map_sum,map_smul,smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun m _ => sum_congr rfl fun l _ => by
    unfold unitLeg
    simp only [smul_smul,mul_assoc,mul_comm]

end Linen
end Moat
