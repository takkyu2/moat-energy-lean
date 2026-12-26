module

public import Moat.VaneMask
public import Moat.AxialShare

/-! # Cutting out both sides of the axial core while keeping the scalar radial profile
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

def rawTip (θ t : ℝ) (k : Site L) :=
  (1-remote θ k)*Cloud.base (shell L t) k

def sleeve (X : Finset (Site L)) (n : ℕ) (θ t : ℝ) := level X (rawTip θ t) n
def escape (X : Finset (Site L)) (n : ℕ) (θ t : ℝ) (k : Site L) := 1-sleeve X n θ t k
def radial (X : Finset (Site L)) (n : ℕ) (t : ℝ) := level X (Cloud.base (shell L t)) n

theorem complement (h : UnitMask f) : UnitMask (fun k => 1-f k) :=
  fun k => ⟨sub_nonneg.mpr (h k).2,sub_le_self _ (h k).1⟩

theorem raw_unit (θ t : ℝ) : UnitMask (rawTip (L:=L) θ t) :=
  unit_mul (complement (remote_unit θ)) (Cloud.base_unit _)

theorem sleeve_unit (X : Finset (Site L)) (n : ℕ) (θ t : ℝ) :
    UnitMask (sleeve X n θ t) := level_unit (raw_unit θ t) X n

theorem escape_unit (X : Finset (Site L)) (n : ℕ) (θ t : ℝ) :
    UnitMask (escape X n θ t) := complement (sleeve_unit X n θ t)

theorem escape_soft (hu : 0 < u) (hu' : u ≤ 1) (hd : 0 < d) (hh : 64 ≤ d*(u*L))
    (θ t : ℝ) (n : ℕ) : Soft d 1 n (escape 𝒳 n θ t) := by
  have he : escape 𝒳 n θ t = level 𝒳 (fun k => 1-rawTip θ t k) n := by
    funext k
    simp only [escape,sleeve,integrate,mul_sub,mul_one,sum_sub_distrib,
      probability (part_pos hu hu')]
  rw [he]
  refine Tray.soften hu hu' hd hh ?_ n
  intro k
  have hx := complement (raw_unit θ t) k
  exact (Screen.unit_sq hx.1 hx.2).trans hx.2

theorem tip_live (ht : ∀ x ∈ X, gap x 0 ≤ u) (hθ : 0 < θ) (hk : sleeve X n θ t k ≠ 0) :
    height k ≤ t+𝚫 ∧ ∃ o, jac o k ≤ 2*θ+𝚫 := by
  obtain ⟨l,hl,he⟩ := level_at ht hk
  have h₁ : l ∈ shell L t := by by_contra hn;exact he (by simp [rawTip,Cloud.base,hn])
  have h₂ : height l ≤ t := mem_shell.mp h₁
  refine ⟨by linarith only [h₂,hl,change_g k l,gap_comm l k],?_⟩
  by_contra! ha
  have hm : ∀ o, 2*θ ≤ jac o l := fun o => by
    linarith only [hl,(perturb o l k).1,gap_comm l k,ha o]
  exact he (by simp [rawTip,remote_core hθ hm])

end Vane
end Moat
