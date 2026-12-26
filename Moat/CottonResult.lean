module

public import Moat.CottonError
public import Moat.CottonCyclic

/-! # A stable trimer test with no logarithmic factor on the replacement error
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

local notation "𝒃" => Fennel.bill σ
variable {g h i j : E}
set_option maxHeartbeats 1200000

local notation "𝑩" => localBill σ t
local notation "𝒕" => (t:ℂ)
local notation "𝖓" => ((4*n:ℝ):ℂ)
local notation "𝓕" => (𝖓 • triple F)
local notation "𝓖" => (𝖓 • G)
theorem compare (ha : 0 ≤ a) (hτ : 0 < τ) (hσ : 0 < σ) (hσ' : σ ≤ 1)
    (ht : σ ≤ t)
    (hg : ∀ k u v, G k u v ≠ 0 → σ^2 ≤ sumSq k u v ∧ strip t k u)
    (hi : ∀ k u v, I k u v ≠ 0 → strip t k u ∧ height v ≤ t) (H J : 𝑲 → 𝑲 → 𝑲 → E) :
    bill a σ G H ≤ Poppy.cost σ I J +
      delta a τ * 𝒃 (G-I) + small a τ t * 𝒃 I +
      front a τ * 𝑩 H + 1/τ * 𝑩 (H-J) := by
  simp only [bill,Poppy.cost,Fennel.bill,localBill,total,mul_sum,←sum_add_distrib,Pi.sub_apply]
  refine sum_le_sum fun k _ => sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
  by_cases hw : strip t k u
  · rw [ite_eq_left hw,ite_eq_left hw]
    have he : charge a σ k u v * change (G k u v) (H k u v) =
        (propagator σ k u v+a*extra σ k u v)*change (G k u v) (H k u v) := by
      by_cases hn : G k u v = 0
      · simp [change,hn]
      rw [decompose (hg k u v hn).1]
    rw [he]
    obtain ⟨hc,hc'⟩ := bounded hσ k u v
    exact stability hτ ha (cap hσ hσ' k u v) hc hc'
      (fun hv => low hσ ht hw (hi k u v hv).2) (G k u v) (H k u v) (J k u v)
  have hh : G k u v = 0 := Classical.byContradiction fun hn => hw (hg k u v hn).2
  have hj : I k u v = 0 := Classical.byContradiction fun hn => hw (hi k u v hn).1
  simp [hh,hj,hw,change]

theorem result (ha : 0 ≤ a) (hτ : 0 < τ) (hσ : 0 < σ) (hσ' : σ ≤ 1)
    (ht : σ ≤ t)
    (hg : ∀ k u v, G k u v ≠ 0 → σ^2 ≤ sumSq k u v ∧ strip t k u)
    (hi : ∀ k u v, I k u v ≠ 0 → strip t k u ∧ height v ≤ t) (hs : separate G)
    (F J : 𝑲 → 𝑲 → 𝑲 → E) (n : ℝ) :
    (4*n)^2 * 𝓛 * (PairLog.weighted a σ (G+F) - PairLog.weighted a σ F) ≤
      Poppy.cost σ I J +
      delta a τ * 𝒃 (((4*n:ℝ):ℂ) • G-I) + small a τ t * 𝒃 I +
      front a τ * 𝑩 (((4*n:ℝ):ℂ) • triple F) +
      1/τ * 𝑩 (((4*n:ℝ):ℂ) • triple F-J) := by
  rw [scaled hs]
  apply compare ha hτ hσ hσ' ht _ hi
  intro k u v hv
  exact hg k u v (fun he => hv (by simp [he]))

end Cotton
end Moat
