module

public import Moat.BambooOverlap

/-! # The observed field gives the sum of the two coordinate traces
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Bamboo
open Moat.Cloud Moat.Pane Moat.Chords Moat.Spectral Moat.Aperture
variable {L : ℕ} [NeZero L] {a b d r s : ℝ} {X E I : Type} [Fintype X]
    [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {Z S : Finset (Site L)} {k x y : Site L}
local notation "𝑲" => Site L
local notation "𝑽" => volume L
set_option maxHeartbeats 700000

open Moat.Mirror Moat.Aegis
local notation "𝑯" => main I r S
local notation "𝑭" => main I r (∅ : Finset 𝑲)
local notation "𝑿" => Space I 𝑲
local notation "𝒀" => Wave 𝑿

open Moat.Skein
variable {V : Site L → Site L → Site L → Wave (Space I (Site L))}
local notation "𝓥" => (two (render (bulk V)))

theorem first (hr : 1 < r) (h : Off S V) (x j : 𝑲) :
    ∑ y, overlap (𝑭 x) (𝑯 y) • 𝓥 x y j = (r:ℂ) • 𝓥 x x j := by
  let u := fun p => ∑ k, plane k x • ∑ q, plane q j • V k p q
  have hu (p : 𝑲) (hp : u p ≠ 0) : p ∉ S := by
    intro hs
    have he (k q) : V k p q = 0 := by_contra fun hn => (h k p q hn).2.1 hs
    exact hp (by simp [u,he])
  have ht (y : 𝑲) : 𝓥 x y j = ∑ p, plane p y • u p := by
    rw [two,render_two]
    simp only [u,smul_sum,smul_comm (plane _ y) (plane _ x)]
    exact sum_comm
  simp_rw [ht]
  exact Bamboo.one hr x hu

theorem second (hr : 1 < r) (h : Off S V) (x j : 𝑲) :
    ∑ y, overlap (𝑭 x) (𝑯 y) • 𝓥 x j y = (r:ℂ) • 𝓥 x j x := by
  let u := fun q => ∑ k, plane k x • ∑ p, plane p j • V k p q
  have hu (q : 𝑲) (hq : u q ≠ 0) : q ∉ S := by
    intro hs
    have he (k p) : V k p q = 0 := by_contra fun hn => (h k p q hn).2.2 hs
    exact hq (by simp [u,he])
  have ht (y : 𝑲) : 𝓥 x j y = ∑ q, plane q y • u q := by
    rw [two,render_two]
    simp only [u,smul_sum,smul_comm (plane _ y) (plane _ x),smul_comm (plane _ y) (plane _ j)]
    conv => rhs;rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  simp_rw [ht]
  exact Bamboo.one hr x hu

theorem contraction (hr : 1 < r) (h : Off S V) (x j : 𝑲) :
    Yarrow.contract 𝑯 (𝑭 x) (𝓥 x) j = (r:ℂ) • Yarrow.traceAt (𝓥 x) x j := by
  simp only [Yarrow.contract,Yarrow.traceAt,smul_add,sum_add_distrib,
    Bamboo.first hr h,Bamboo.second hr h]

end Bamboo
end Moat
