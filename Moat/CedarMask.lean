module

public import Moat.GroveSignal
public import Moat.VaneCenter
public import Moat.AxialShare
public import Moat.ThicketWide

/-! # A narrow axial sleeve and the band needed to extend it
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

def tips (θ : ℝ) (k : Site L) := ∑ o, tip θ o k

def sleeve (L : ℕ) [NeZero L] (θ u σ : ℝ) (k : Site L) :=
  Vane.radial (Cloud.part L u) 6 (2*σ) k * tips θ k

def strip (L : ℕ) [NeZero L] (θ σ b : ℝ) :=
  Axial.core (L:=L) θ (2*b) - Axial.core θ (2*σ)

def high (L : ℕ) [NeZero L] (θ u σ b : ℝ) :=
  level (Cloud.part L u) (strip L θ σ b) 6

def front (L : ℕ) [NeZero L] (r τ b : ℝ) (o : Bool) :=
  Screen.front (pieces L r) (Fan.leg τ b ∘ turn o)

def smooth (L : ℕ) [NeZero L] (r τ b u : ℝ) (o : Bool) (i : Site L) :=
  level (Cloud.part L u) (front L r τ b o i) 6

def outer (τ : ℝ) (o : Bool) : Site L → ℝ := Fan.band τ ∘ turn o

theorem shell_iff (k : Site L) (b : ℝ) : k ∈ shell L b ↔ height k ≤ b := mem_shell

theorem front_eq (r τ b : ℝ) (o : Bool) :
    front L r τ b o = fun i => cut (shell L b) (Screen.front (pieces L r) (outer τ o) i) := by
  rw [←Relay.cut_front]
  have he : Fan.leg τ b ∘ turn o = cut (shell L b) (outer τ o) := by
    funext k
    simp only [Function.comp_apply,Fan.leg,outer,cut,shell_iff,turn_height]
  rw [front,he]

theorem cap_eq (θ b : ℝ) (k : Site L) :
    Axial.core θ b k = if height k ≤ b then tips θ k else 0 := by
  by_cases he : height k ≤ b <;> simp only [Axial.core,Axial.cap,cut,shell_iff,tips,he,↓reduceIte,sum_const_zero]

theorem tips_unit (hθ : 0 < θ) (ht : 2*θ ≤ 1/4) (hk : height k ≤ 1/4) :
    0 ≤ tips θ k ∧ tips θ k ≤ 1 := by
  simpa only [cap_eq,ite_eq_left hk] using Axial.core_unit hθ ht (le_refl (1/4)) k

omit [NeZero L] in
theorem tips_lip (hθ : 0 < θ) (k q : Site L) :
    |tips θ k - tips θ q| ≤ 20*gap k q/θ := by
  rw [tips,tips,←sum_sub_distrib,Fintype.sum_bool]
  exact (abs_add_le ..).trans ((add_le_add (tip_lip hθ le_rfl true _ _)
    (tip_lip hθ le_rfl false _ _)).trans_eq (by ring))

omit [NeZero L] in
theorem outer_unit (hτ : 0 < τ) (o : Bool) : UnitMask (outer (L:=L) τ o) :=
  fun _ => Fan.band_unit hτ _

omit [NeZero L] in
theorem outer_lip (hr : 0 < r) (hτ : r ≤ τ) (o : Bool) (k q : Site L) :
    |outer τ o k-outer τ o q| ≤ 10*gap k q/r := by
  have hh := (Fan.tame_band hr hτ).2.2 (turn o k) (turn o q)
  rwa [turn_gap] at hh

structure Layout (L : ℕ) [NeZero L] (θ τ r b u σ : ℝ) : Prop where
  frame : Frame r (pieces L r)
  short : r ≤ 1/1000
  scale : r ≤ θ
  tips : 2*θ ≤ 1/4
  side : r ≤ τ
  bound : 3*b ≤ r
  smooth : 0 < u
  small : u ≤ 1/20
  motion : 48*u ≤ σ
  depth : σ ≤ b
  mesh : 1 ≤ σ*L

theorem Layout.ready (s : Layout L θ τ r b u σ) : 0 < ((𝒳).card:ℝ) :=
  Tray.part_pos s.smooth (by linarith only [s.small])

theorem Layout.near (s : Layout L θ τ r b u σ) : ∀ v ∈ 𝒳, gap v 0 ≤ u :=
  Vane.inside s.smooth s.small

theorem Layout.pos (s : Layout L θ τ r b u σ) : 0 < σ :=
  by linarith only [s.smooth,s.motion]

theorem Layout.delta (s : Layout L θ τ r b u σ) : 𝚫 ≤ σ/4 :=
  by norm_num;linarith only [s.motion]

theorem Layout.layer (s : Layout L θ τ r b u σ) :
    Ribbon.Layer L r (3*b) :=
  ⟨by linarith only [s.pos,s.depth],s.bound,s.short,
    s.mesh.trans (mul_le_mul_of_nonneg_right (by linarith only [s.pos,s.depth]) (Nat.cast_nonneg _))⟩

end Cedar
end Moat
