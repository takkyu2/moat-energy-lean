module

public import Moat.GinkgoFour

/-! # Twelve placements of the ordered external legs
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Ginkgo
open Moat.Mirror Moat.Spectral Moat.Skein Moat.Aegis
variable {L : ℕ} [NeZero L] {I E : Type} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {k u l p v P : Site L} {r a σ : ℝ} {S : Finset (Site L)} {ψ : Wave (Site L)}
local notation "𝑿" => Wave (Space I (Site L))
local notation "𝑽" => volume L
local notation "𝑲" => Site L

open Moat.Chords
variable {B G : Site L → Site L → Site L → Site L → E}
    {F : Site L → Site L → Site L → Site L → ℝ}
set_option maxHeartbeats 800000

def turns {X : Type} [Add X] (B : 𝑲 → 𝑲 → 𝑲 → 𝑲 → X) (k u l v : 𝑲) :=
  B k u l v + B u l v k + B l v k u + B v k u l

def inside {X : Type} [Add X] (B : 𝑲 → 𝑲 → 𝑲 → 𝑲 → X) (k u l v : 𝑲) :=
  B k u l v + B k l v u + B k v u l

def orbit {X : Type} [Add X] (B : 𝑲 → 𝑲 → 𝑲 → 𝑲 → X) := turns (inside B)

theorem rotate (F : 𝑲 → 𝑲 → 𝑲 → 𝑲 → ℝ) :
    total (fun k u l v => F u l v k) = total F := by
  unfold total
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem turn_sum (F : 𝑲 → 𝑲 → 𝑲 → 𝑲 → ℝ) :
    total (turns F) = 4*total F := by
  have ha := rotate F
  have hb := rotate fun k u l v => F u l v k
  have hc := rotate fun k u l v => F l v k u
  simp only [total,turns,sum_add_distrib] at ha hb hc ⊢
  linarith only [ha,hb,hc]

theorem in_sum (F : 𝑲 → 𝑲 → 𝑲 → 𝑲 → ℝ) :
    total (inside F) = 3*total F := by
  simp only [total,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have ha := PairLog.rotate_three (F k)
  have hb := PairLog.rotate_three fun u l v => F k l v u
  simp only [PairLog.total,inside,sum_add_distrib,←mul_sum] at ha hb ⊢
  linarith only [ha,hb]

theorem orbit_sum (F : 𝑲 → 𝑲 → 𝑲 → 𝑲 → ℝ) :
    total (orbit F) = 12*total F := by rw [orbit,turn_sum,in_sum];ring

omit [NeZero L] [InnerProductSpace ℂ E] in
theorem orbit_cycle (B : 𝑲 → 𝑲 → 𝑲 → 𝑲 → E) (k u l v : 𝑲) :
    orbit B u l v k = orbit B k u l v := by
  unfold orbit turns
  abel

theorem orbit_pair
    (hG : ∀ k u l v, G u l v k = G k u l v)
    (hG' : ∀ k u l v, G k l v u = G k u l v)
    (B : 𝑲 → 𝑲 → 𝑲 → 𝑲 → E) :
    pairing (orbit B) G = 12*pairing B G := by
  have hh (k u l v : 𝑲) :
      (⟪inside B k u l v,G k u l v⟫_ℂ).re =
        inside (fun k u l v => (⟪B k u l v,G k u l v⟫_ℂ).re) k u l v := by
    simp only [inside,inner_add_left,Complex.add_re,hG' k l v u,hG' k u l v]
  rw [pairing,pairing,←orbit_sum]
  refine congrArg total (funext fun k => funext fun u => funext fun l => funext fun v => ?_)
  simp only [orbit,turns,inner_add_left,Complex.add_re,←hh,hG l v k u,hG u l v k,hG k u l v]

end Ginkgo
end Moat
