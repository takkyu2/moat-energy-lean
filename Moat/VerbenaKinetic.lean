module

public import Moat.VerbenaBill

/-! # Kinetic duality including the cost of the transferred contact term
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Verbena
open Moat.Mirror Moat.Spectral Moat.Aegis
open Moat.Ginkgo (both send transport coeff weightedSum)
variable {L : ℕ} [NeZero L] {I J K N : Type}
    [Fintype I] [Fintype J] [Fintype K] [Fintype N] [Nonempty I]
    {r a σ d e B D M : ℝ} {S : Finset (Site L)} {ψ : Wave (Site L)}
    {f : Site L → ℝ} {i : I}
    {Y P : Site L → Site L → Site L → Wave (Space I (Site L))}
    {F : Site L → Site L → Wave (Space I (Site L))}
    {A : Skein.Symbol L J} {C : Skein.Symbol L K} {G : Symbol L N}
    {U : Input L J (Wave (Space I (Site L)))} {R : Input L K (Wave (Space I (Site L)))}
    {Q : Input L N (Wave (Space I (Site L)))}
local notation "𝑯" => main I r S
local notation "𝑨" => send (both f) P
local notation "𝑫" => (Y-transport r i f P)
set_option maxHeartbeats 1100000


theorem kinetic (ha : 0 ≤ a) (hψ : Fits .hard ψ) (hr : 1 < r) (hr' : r ≤ 2) (hσ : 0 < σ)
    (hj : ∀ k p, F k p ≠ 0 → p ∉ S)
    (hy : Skein.Off S 𝑫) (h₃ : ∀ k u v, 𝑫 k u v ≠ 0 → σ^2 ≤ PairLog.sumSq k u v)
    (hb : Ginkgo.Off S 𝑨) (h₄ : ∀ k u l v, 𝑨 k u l v ≠ 0 → σ^2 ≤ Ginkgo.square k u l v)
    (hd : 0 < d) (hl : Atlas.step L ≤ d) (he : 0 < e) (he' : e ≤ 1)
    (hA : Skein.Regular d B 6 A) (hC : Skein.Regular d D 8 C) (hG : Regular d M 12 G)
    (hf : Skein.build A U = Skein.pad F)
    (hv : Skein.build C R = Skein.bulk (PairLog.coefficient σ 𝑫))
    (ht : build G Q = bulk (coeff σ 𝑨)) :
    |Skein.direct r F ψ + Skein.three r Y ψ| ≤
      √(r*Skein.directPrice a F + r^2*PairLog.weighted a σ 𝑫 + r^3*weightedSum a σ 𝑨 +
        lossFactor a*remainder e d B D M 𝑯 U R Q) * √(Truncated.cost a ψ) := by
  refine (Ginkgo.kinetic ha hψ hr hσ hj hy h₃ hb h₄).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
  exact bill (Aegis.main_gram I hr S) hr.le hr' ha hd hl he he' hA hC hG hf hv ht (same f P)

end Verbena
end Moat
