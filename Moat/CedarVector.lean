module

public import Moat.CedarRows
public import Moat.CedarTail
public import Moat.StemCost

/-! # Pointwise and row estimates for the difference of the two front lists
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Cedar

open Moat.Chords Moat.Pane Moat.Spectral Moat.Across Moat.Shear Moat.EdgeMask
open Moat.Tray Moat.Cloud
variable {L N j : ℕ} [NeZero L] {Z X S : Finset (Site L)} {k p q i : Site L}
    {θ τ r b d u σ h t e R α η a c ε : ℝ} {o : Bool}
    {f g₀ : Site L → ℝ} {H F : Site L → Site L → ℝ}
    {ψ : Wave (Site L)}
local notation "𝑉" => volume L
local notation "𝒳" => Cloud.part L u
local notation "𝒵" => pieces L r
local notation "𝚫" => (2*((6:ℕ):ℝ)*u)

variable {n : ℕ} (s : Layout L θ τ r b u σ)
local notation "𝒟" => strip L θ σ b
local notation "𝒜" => high L θ u σ b
local notation "𝓕" => front L r τ b o
local notation "𝓗" => smooth L r τ b u o
local notation "𝜈" => sleeve L θ u σ

local notation "𝓔" => mismatch L θ u σ b
local notation "𝓓" => (front L r τ b o - smooth L r τ b u o)
local notation "𝓑" => shell L (3*b)

include s

theorem delta_live (hk : 𝓓 i k ≠ 0) : height k ≤ 3*b ∧ gap k i ≤ 15*r := by
  by_cases hh : 𝓕 i k = 0
  · have ha : 𝓗 i k ≠ 0 := fun he => hk (by simp [hh,he])
    have hx := smooth_live s ha
    exact ⟨hx.1,hx.2.1⟩
  have hx := original_live s hh
  exact ⟨by linarith only [hx.1,s.pos,s.depth],by linarith only [hx.2.1,s.frame.1]⟩

theorem short_delta (S : Finset (Site L)) : Ribbon.Short r S 𝓓 := by
  intro i k _ he
  linarith only [(delta_live s he).2,s.frame.1]

theorem short_front (S : Finset (Site L)) : Ribbon.Short r S 𝓕 := by
  intro i k _ he
  linarith only [(original_live s he).2.1,s.frame.1]

theorem original_bound (S : Finset (Site L)) : Ribbon.Bounded 𝒵 S 1 𝓕 := by
  refine ⟨fun k _ => few s k ?_,fun i k _ => original s i k o⟩
  intro i he
  linarith only [(original_live s he).2.1,s.frame.1]

theorem delta_bound (S : Finset (Site L)) : Ribbon.Bounded 𝒵 S 2 𝓓 := by
  refine ⟨fun k _ => few s k (fun _ he => (delta_live s he).2),?_⟩
  intro i k _
  exact (abs_sub ..).trans ((add_le_add (original s i k o) (smooth_size s i k o)).trans_eq
    (by ring))

theorem delta_fine (hs : S ⊆ shell L (b/2)) :
    Ribbon.Bounded 𝒵 S (1100*𝚫/r) 𝓓 := by
  refine ⟨fun k _ => few s k (fun _ he => (delta_live s he).2),?_⟩
  intro i k hk
  have hh := (shell_iff ..).mp (hs hk)
  change |𝓕 i k - 𝓗 i k| ≤ _
  rw [abs_sub_comm]
  apply approx s.ready s.near
  intro p hp
  have hb := hp.trans s.delta
  have he : height p ≤ b := by linarith only [hh,change_g p k,hb,s.pos,s.depth]
  have hk' : height k ≤ b := by linarith only [hh,s.pos,s.depth]
  simp only [front_eq,cut,shell_iff,ite_eq_left he,ite_eq_left hk']
  refine (front_move s.frame s.side o i p k).trans ?_
  have := s.frame.1
  gcongr

theorem front_ball (o : Bool) (k : Site L) :
    Tray.Ball 1 (fun i => front L r τ b o i k) := by
  have hh := Screen.front_sq s.frame.admissible (Fan.leg τ b ∘ turn o) k
  have he : UnitMask (Fan.leg (L:=L) τ b) := by
    intro p
    rw [Fan.leg,cut]
    split
    · exact Fan.band_unit (s.frame.1.trans_le s.side) _
    simp
  exact hh.trans (Stem.flat ((abs_of_nonneg (he _).1).trans_le (he _).2))

theorem regular (hd : 0 < d) (hl : 64 ≤ d*(u*L)) :
    Soft d 1 6 𝒜 ∧ Coeff d 1 6 (fun k i => 𝓗 i k) := by
  have h₀ := s.smooth
  have hu : u ≤ 1 := by linarith only [s.small]
  refine ⟨Tray.soften h₀ hu hd hl (fun k =>
    Stem.flat ((abs_of_nonneg (strip_unit s k).1).trans_le (strip_unit s k).2)) 6,?_⟩
  have he : (fun k i => 𝓗 i k) = run 𝒳 (fun k i => 𝓕 i k) 6 := by
    funext k i
    rw [smooth,integrate,Tray.expand]
  rw [he]
  exact fun _ hp x => regular_run h₀ hu hd hl (front_ball s o) hp 6 x

end Cedar
end Moat
