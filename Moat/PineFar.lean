module

public import Moat.MeadowBalance
public import Moat.CedarFirst

/-! # Separating the transition at the radial boundary from angular smoothing
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Pine
open Moat.Chords Moat.Shear Moat.Across Moat.Spectral Moat.Dual Moat.Record Moat.EdgeMask
variable {L N j n : ℕ} [NeZero L] {X : Finset (Site L)} {k : Site L}
    {T U : Tag L} {ψ : Wave (Site L)} {f g₀ : Site L → ℝ}
    {ν α μ t ε σ r s d ξ : ℝ}
local notation "𝑉" => volume L
local notation "𝚫" => (2*(n:ℝ)*μ)
local notation "𝑨" => (1024*10*10*𝚫/α)
local notation "𝑭" => Vane.far X n α (2*t)

theorem far_low (hx : 0 < (X.card:ℝ)) (hu : ∀ v ∈ X, gap v 0 ≤ μ)
    (ha : 0 < α) (ht : 𝚫 ≤ t) (k : Site L) :
    |cut (shell L t) 𝑭 k-cut (shell L t) (remote α) k| ≤ 𝑨 := by
  simp only [cut]
  split
  next hk =>
    have he : height k ≤ t := mem_shell.mp hk
    refine Cedar.approx hx hu ?_
    intro q hq
    have hq' : q ∈ shell L (2*t) := (Cedar.shell_iff ..).mpr
      (by linarith only [he,change_g q k,hq,ht])
    simp only [Cloud.base,ite_eq_left hq',mul_one]
    exact ((remote_smooth ha le_rfl).lip q k trivial trivial).trans (by gcongr)
  rw [sub_zero,abs_zero]
  have hμ : 0 ≤ μ := by
    obtain ⟨v,hv⟩ := card_pos.mp (by exact_mod_cast hx : 0 < X.card)
    exact (gap_nonneg v 0).trans (hu v hv)
  positivity

theorem far_radial (hu : ∀ v ∈ X, gap v 0 ≤ μ) (ht : 𝚫 ≤ t) :
    cut (shell L (3*t)) 𝑭 = 𝑭 := by
  apply Cedar.inside
  intro k hk
  obtain ⟨l,hl,he⟩ := Vane.level_at hu hk
  have h₂ : l ∈ shell L (2*t) := by
    by_contra hn;exact he (by simp [Cloud.base,hn])
  have h₃ : height l ≤ 2*t := mem_shell.mp h₂
  linarith only [h₃,ht,hl,gap_comm l k,change_g k l]

end Pine
end Moat
