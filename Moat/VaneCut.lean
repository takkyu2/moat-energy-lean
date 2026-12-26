module

public import Moat.VaneCenter
public import Moat.VaneRows

/-! # Automatic three-body denominator cutoff for every live transverse total
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Vane

open Moat.Chords Moat.Shear Moat.Spectral Moat.Sill Moat.Plateau Moat.Aperture
variable {L : ℕ} [NeZero L] {Z Y W X : Finset (Site L)}
  {k l v q p i j : Site L} {α η A C B d t r a w u s ε b δ e ρ σ : ℝ} {n : ℕ}
  {o : Bool} {m f h g₀ μ : Site L → ℝ} {U : Bool → Site L → ℝ}
local notation "𝒴" => disk L r
local notation "𝒲" => disk L (r+16*s)
local notation "𝒳" => Cloud.part L u
local notation "𝑉" => volume L

open Moat.EdgeMask Moat.Across Moat.Tray
variable {θ h₀ T : ℝ}
local notation "𝚫" => (2*(n:ℝ)*u)

open Moat.Compass
variable {J : Type} [Fintype J] {M : Site L → J → ℝ} {p₀ : ℝ}

theorem close (hα : 0 < α) (hη : η ≤ 2*α)
    (h : Sheets α η p₀ A M) (hM : M (k+q) ≠ 0) (hb : p₀ ≤ T)
    (hk : height k ≤ T) (hq : height q ≤ T) :
    ∃ o, jac o k ≤ η/4+Fringe.factor (2*α)*T ∨ jac o q ≤ η/4+Fringe.factor (2*α)*T := by
  obtain ⟨o,l,v,⟨hl,hv,hg,hj,_,ha⟩,_⟩ := h _ hM
  have hu := (height_nonneg _).trans hk
  refine ⟨o,?_⟩
  rcases Fringe.match_pair (show 0 < 2*α by positivity) hu
    (hj.trans (by linarith only [hη])) ha (hl.trans hb) (hv.trans hb) hk hq
      (by linarith only [gap_comm (l+v) (k+q),hg,hb,hu]) with he|he
  · exact Or.inl (by linarith only [he,hj,(perturb o l k).1,gap_comm l k,gap_nonneg v q])
  exact Or.inr (by linarith only [he,hj,(perturb o l q).1,gap_comm l q,gap_nonneg v k])

theorem cutoff (hx : 0 < (X.card:ℝ)) (ht : ∀ x ∈ X, gap x 0 ≤ u)
    (hθ : 0 < θ) (hα : 0 < α) (hη : η ≤ 2*α)
    (h : Sheets α η p₀ A M) (hM : M (k+q) ≠ 0) (hb : p₀ ≤ T)
    (hσ : 0 < σ) (hT : σ ≤ T) (h₁ : η/4+Fringe.factor (2*α)*T+𝚫 ≤ θ)
    (h₂ : σ+𝚫 ≤ t) (hm : -(escape X n θ t k * escape X n θ t q) ≠ 0)
    (v : Site L) : σ^2 ≤ PairLog.sumSq k q v := by
  by_contra! hn
  unfold PairLog.sumSq at hn
  have hk : height k ≤ σ := le_of_sq_le_sq
    (by linarith only [hn,sq_nonneg (height q),sq_nonneg (height v)]) hσ.le
  have hq : height q ≤ σ := le_of_sq_le_sq
    (by linarith only [hn,sq_nonneg (height k),sq_nonneg (height v)]) hσ.le
  obtain ⟨o,he|he⟩ := close hα hη h hM hb (hk.trans hT) (hq.trans hT)
  · exact hm (by rw [covered hx ht hθ ((add_le_add he le_rfl).trans h₁)
      ((add_le_add hk le_rfl).trans h₂),zero_mul,neg_zero])
  exact hm (by rw [covered hx ht hθ ((add_le_add he le_rfl).trans h₁)
    ((add_le_add hq le_rfl).trans h₂),mul_zero,neg_zero])

end Vane
end Moat
