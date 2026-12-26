module

public import Moat.CottonWeight
public import Moat.CottonScalar

/-! # Polarization after a recoil is inserted in one cyclic ordering
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Cotton
open Moat.Chords Moat.PairLog
variable {L : ℕ} [NeZero L] {k u v l q P : Site L}
    {r w a b c σ t τ e δ α B D C R M n : ℝ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U V W Z : Site L → Site L → E} {F G H I J : Site L → Site L → Site L → E}
    {m : Site L → Site L → ℝ}
local notation "𝑉" => volume L
local notation "𝑐" => (2/𝑉^2)
local notation "𝑲" => Site L
local notation "𝒑" => propagator σ k u v
local notation "𝒔" => sumSq k u v
set_option maxHeartbeats 800000

local notation "𝒇" => (fun k u v => change (G k u v) (triple F k u v))
local notation "𝑳" => (fun k u v => leg a k * propagator σ k u v^2)
local notation "𝑭" => (PairLog.weighted a σ)
local notation "𝓛" => (𝑉^2/2)

def separate (G : 𝑲 → 𝑲 → 𝑲 → E) :=
  ∀ k u v, G k u v ≠ 0 → G u v k = 0

omit [NeZero L] in
theorem one (hs : separate G) (k u v : 𝑲) (y : E) :
    change (triple G k u v) y =
      change (G k u v) y + change (G u v k) y + change (G v k u) y := by
  by_cases hk : G k u v = 0
  · by_cases hu : G u v k = 0
    · simp [change,triple,hk,hu]
    simp [change,triple,hk,hs _ _ _ hu]
  have hv : G v k u = 0 := by
    by_contra hn
    exact hk (hs _ _ _ hn)
  simp [change,triple,hs _ _ _ hk,hv]

omit [NeZero L] in
theorem unfold_change (hs : separate G) (k u v : 𝑲) :
    ‖triple (G+F) k u v‖^2-‖triple F k u v‖^2 =
      𝒇 k u v + 𝒇 u v k + 𝒇 v k u := by
  have he : triple (G+F) k u v = triple G k u v + triple F k u v := by
    simp only [triple,Pi.add_apply]; abel
  dsimp only
  rw [he,Cotton.add,add_sub_cancel_left,one hs,
    triple_rotate F u v k,triple_rotate F k u v]

theorem polar (hs : separate G) (a σ : ℝ) :
    𝓛 * (PairLog.weighted a σ (G+F) - PairLog.weighted a σ F) =
      total (fun k u v => charge a σ k u v * 𝒇 k u v) := by
  let D := 𝒇
  let M := fun k u v : 𝑲 => leg a k * propagator σ k u v^2
  have h₁ := rotate_three (fun k u v => M v k u * D k u v)
  have h₂ := rotate_three (fun k u v => M u v k * D k u v)
  have h₃ := rotate_three (fun k u v => M v k u * D u v k)
  have hi : 𝓛 * (PairLog.weighted a σ (G+F) - PairLog.weighted a σ F) =
      total (fun k u v => M k u v * (D k u v + D u v k + D v k u)) := by
    rw [mul_sub,price,price]
    simp only [total,←sum_sub_distrib]
    refine sum_congr rfl fun k _ => sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    dsimp only [M,D]
    rw [←mul_sub,←mul_sub,unfold_change hs,mul_assoc]
  have hh : total (fun k u v => charge a σ k u v * 𝒇 k u v) =
      total (fun k u v => (M k u v+M u v k+M v k u)*D k u v) := by
    refine sum_congr rfl fun k _ => sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    dsimp only [M,D]
    rw [charge,prop_rotate σ u v k,prop_rotate σ k u v]
    ring
  rw [hi,hh]
  simp only [total,add_mul,mul_add,sum_add_distrib] at h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃]

def bill (a σ : ℝ) (G H : 𝑲 → 𝑲 → 𝑲 → E) :=
  total fun k u v => charge a σ k u v * change (G k u v) (H k u v)

theorem scaled (hs : separate G) (a σ t : ℝ) (F : 𝑲 → 𝑲 → 𝑲 → E) :
    t^2 * 𝓛 * (PairLog.weighted a σ (G+F) - PairLog.weighted a σ F) =
      bill a σ ((t:ℂ) • G) ((t:ℂ) • triple F) := by
  rw [mul_assoc,polar hs]
  simp only [bill,total,Pi.smul_apply,point,mul_sum]
  refine sum_congr rfl fun k _ => sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  ring

end Cotton
end Moat
