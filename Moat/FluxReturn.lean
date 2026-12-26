module

public import Moat.FluxEstimate
public import Moat.FluxAtom

/-! # The sharp weighted three-leg price per unit of the original secondary input
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Flux

open Moat.Chords Moat.Mirror
variable {L : ℕ} [NeZero L] {I J H E : Type} [Fintype I] [Fintype J] [Fintype H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {k q v P : Site L} {r t w u a b e δ σ α d B D : ℝ}
  {W : Site L → J × H → ℝ} {Q : J → H → Site L → ℝ}
  {M : Site L → Site L → J → ℝ} {T : Skein.Input L J E} {m : Site L → Site L → ℝ}
local notation "𝑉" => volume L

open Moat.PairLog Moat.Shear
variable {z : Site L → ℝ} {R : Site L → Site L → ℝ} {A : ℝ}

theorem returned (hσ : 0 < σ) (hσ' : σ ≤ 1) (hw : 0 < w) (hw' : w ≤ 1)
    (he : 0 ≤ e) (he' : e ≤ 1) (he₀ : e*log (1/w) ≤ 1)
    (hs : Atlas.step L ≤ e*σ) (hm : 1 ≤ σ*L) (hL : 1 ≤ w*L)
    (hα : 0 < α) (ha : 0 ≤ a) (hA : 0 ≤ A)
    (hz : ∀ v, 0 < z v ∧ z v ≤ 1)
    (h : ∀ P v j h, W P (j,h) ≠ 0 → Q j h v ≠ 0 →
      z v ≤ R P v ∧ R P v ≤ 1 ∧ ∑ i, W P i ^ 2 ≤ A*π*(R P v))
    (hb : ∀ j, tally (fun v => tariff a σ w (z v) v) Q j ≤ B)
    (ht : ∀ P v j h, W P (j,h) ≠ 0 → Q j h v ≠ 0 → 10^16*PairLog.radius σ v ≤ α^2)
    (hp : ∀ P v j h, W P (j,h) ≠ 0 → Q j h v ≠ 0 →
      ∃ o k l, Arc α (e*α/10^9) σ o P k l ∧ jac o l = R P v)
    (hf : ∀ k q, |m k q| ≤ 1) (T : Skein.Input L J E) :
    PairLog.weighted a σ (outgoing m (source (collapse W Q) T)) ≤
      (2/𝑉)*(A*(B*∑ y, ∑ j, ‖T y j‖^2)) := by
  have hv := volume_pos L
  refine (PairLog.truncated hσ hσ' hw hw' he he' he₀ hs hm hL hα R
    (Flux.contract hf (source (collapse W Q) T)) ?_ ?_ ha).trans
      (mul_le_mul_of_nonneg_left (estimate ha hw hw' hσ hA hz h hb T) (by positivity))
  · intro P v hv
    obtain ⟨i,j,hi,hj⟩ := witness hv
    exact ht _ _ i j hi hj
  intro P v hv
  obtain ⟨i,j,hi,hj⟩ := witness hv
  exact hp _ _ i j hi hj

theorem inactive {S : Finset (Site L)}
    (hq : ∀ P v j h, W P (j,h) ≠ 0 → Q j h v ≠ 0 → v ∉ S)
    (hm : ∀ k q, m k q ≠ 0 → k ∉ S ∧ q ∉ S) (T : Skein.Input L J E) :
    Skein.Off S (outgoing m (source (collapse W Q) T)) := by
  intro k q v hv
  have hp : m k q ≠ 0 := fun he => hv (by simp [outgoing,he])
  have hx : source (collapse W Q) T (k+q) v ≠ 0 := fun he => hv (by simp [outgoing,he])
  obtain ⟨i,j,hi,hj⟩ := witness hx
  exact ⟨(hm _ _ hp).1,(hm _ _ hp).2,hq _ _ i j hi hj⟩

end Flux
end Moat
