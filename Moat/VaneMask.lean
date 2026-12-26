module

public import Moat.VaneWindow
public import Moat.EdgeSend

/-! # A smooth radial and angular far mask obtained from one bounded scalar input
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

def broad (X : Finset (Site L)) (n : ℕ) (α : ℝ) :=
  level X (remote α) n

def far (X : Finset (Site L)) (n : ℕ) (α T : ℝ) :=
  level X (fun k => remote α k * Cloud.base (shell L T) k) n

theorem inside (hu : 0 < u) (hu' : u ≤ 1/20) :
    ∀ x ∈ 𝒳, gap x 0 ≤ u := fun _ hx => (mem_filter.mp ((Cloud.part_bound hu hu').2 hx)).2

theorem level_unit (hf : UnitMask f) (X : Finset (Site L)) (n : ℕ) :
    UnitMask (level X f n) := by
  rw [reverse]
  exact Cloud.soften_unit _ hf n

theorem level_at (ht : ∀ x ∈ X, gap x 0 ≤ u) (hf : level X f n k ≠ 0) :
    ∃ l, gap l k ≤ 𝚫 ∧ f l ≠ 0 := by
  by_contra! he
  have hx : X.Nonempty ∨ X = ∅ := eq_empty_or_nonempty X |>.symm
  rcases hx with hx|rfl
  · exact hf (level_same (by exact_mod_cast card_pos.mpr hx) ht he)
  cases n with
  | zero => exact hf (he k (by simp [gap_zero]))
  | succ n => exact hf (by simp [level_succ])

theorem far_unit (X : Finset (Site L)) (n : ℕ) (α T : ℝ) :
    UnitMask (far X n α T) :=
  level_unit (unit_mul (remote_unit _) (Cloud.base_unit _)) _ _

theorem far_soft (hu : 0 < u) (hu' : u ≤ 1) (hd : 0 < d) (hh : 64 ≤ d*(u*L))
    (α T : ℝ) (n : ℕ) : Soft d 1 n (far 𝒳 n α T) := by
  refine Tray.soften hu hu' hd hh ?_ n
  intro k
  have he := unit_mul (remote_unit α) (Cloud.base_unit (shell L T)) k
  exact (Screen.unit_sq he.1 he.2).trans he.2

theorem supported (ht : ∀ x ∈ X, gap x 0 ≤ u) (hα : 0 < a)
    (ha : α+𝚫 ≤ a) (hb : T+𝚫 ≤ B*w) : Tariff.Supported α B w (far X n a T) := by
  refine ⟨far_unit X n a T,fun k hk => ?_⟩
  obtain ⟨l,hl,he⟩ := level_at ht hk
  have h₁ := remote_live hα (left_ne_zero_of_mul he)
  have h₂ : l ∈ shell L T := by
    by_contra hn; exact he (by simp [Cloud.base,hn])
  have h₃ : height l ≤ T := mem_shell.mp h₂
  refine ⟨fun o => ?_,by linarith only [h₃,hb,hl,gap_comm l k,change_g k l]⟩
  linarith only [ha,hl,h₁ o,(perturb o k l).1]

theorem core (hx : 0 < (X.card:ℝ)) (ht : ∀ x ∈ X, gap x 0 ≤ u)
    (hα : 0 < α) (hk : height k + 𝚫 ≤ T) (ha : ∀ o, 2*α+𝚫 ≤ jac o k) :
    far X n α T k = 1 := by
  refine level_same hx ht ?_
  intro p hp
  have he : p ∈ shell L T := mem_shell.mpr (by
    change height p ≤ T;linarith only [change_g p k,hp,hk])
  have hj : ∀ o, 2*α ≤ jac o p := fun o => by
    linarith only [ha o,hp,gap_comm k p,(perturb o p k).1]
  simp only [remote_core hα hj,Cloud.base,if_pos he,one_mul]

end Vane
end Moat
