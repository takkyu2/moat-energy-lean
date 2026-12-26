module

public import Moat.CedarFirst

/-! # Separating the transition layer from the small vector error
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

open Moat.Dual Moat.Localized Moat.Record
variable {A B w : ℝ} {M : Family L Unit (Site L)}
local notation "𝚵" => Relay.rankFee L r (3*b) N
local notation "𝑬" => (h*√N)
local notation "𝚪" => (10^8*𝚵*(𝑬/b))

def edge (H : Site L → Site L → ℝ) (t : ℝ) := fun i => cut (shell L t) (H i)
local notation "𝓛" => edge 𝓓 (b/2)

theorem from_diff {u v a b : ℝ} (h : |u-v| ≤ a) (k : |v| ≤ b) :
    |u| ≤ a+b := by
  have hh := abs_sub_le u v 0
  rw [sub_zero,sub_zero] at hh
  exact hh.trans (add_le_add h k)

include s

theorem low_edge (R : Finset (Site L)) :
    Ribbon.Bounded 𝒵 R (1100*𝚫/r) 𝓛 ∧ Ribbon.Short r R 𝓛 := by
  have hu := s.smooth
  have hr := s.frame.1
  have hh (i k : Site L) (hk : 𝓛 i k ≠ 0) : gap k i ≤ 15*r :=
    (delta_live s (i:=i) (k:=k) (o:=o) (fun he => hk (by simp only [edge,cut,he,ite_self]))).2
  refine ⟨⟨fun k _ => few s k (fun i => hh i k),?_⟩,fun i k _ he => ?_⟩
  · intro i k _
    simp only [edge,cut]
    split
    next hk => exact (delta_fine s (subset_refl _)).size i k hk
    rw [abs_zero];positivity
  linarith only [hh i k he,hr]

theorem high_edge (R : Finset (Site L)) :
    Ribbon.Bounded 𝒵 R 2 (𝓓-𝓛) ∧ Ribbon.Short r R (𝓓-𝓛) := by
  have hh (i k : Site L) (hk : (𝓓-𝓛) i k ≠ 0) : gap k i ≤ 15*r :=
    (delta_live s (i:=i) (k:=k) (o:=o) (fun he => hk (by
      simp only [Pi.sub_apply,edge,cut] at he ⊢;simp [he]))).2
  refine ⟨⟨fun k _ => few s k (fun i => hh i k),?_⟩,fun i k _ he => ?_⟩
  · intro i k _
    change |𝓓 i k - cut (shell L (b/2)) (𝓓 i) k| ≤ _
    rw [cut]
    split
    · rw [sub_self,abs_zero];positivity
    rw [sub_zero]
    exact (delta_bound s R).size i k ‹k ∈ R›
  linarith only [hh i k he,s.frame.1]

theorem vector_error (hψ : State .hard N ψ) (he : kinetic ψ ≤ h^2*N) (hh : 0 < h)
    (hm : Free M) (hu : 1100*𝚫 ≤ σ) :
    |line M ψ 𝒜 𝓓| ≤ 5*𝚪 := by
  let a := 1100*𝚫/r
  have ht := s.frame.1
  have hs := s.pos.trans_le s.depth
  have h₀ := s.smooth
  have ha : 0 ≤ a := by unfold a;positivity
  have hx : a*b ≤ σ := by
    rw [show a*b = (1100*𝚫*b)/r by unfold a;ring,div_le_iff₀ ht]
    exact mul_le_mul hu (by linarith only [s.bound,hs]) hs.le s.pos.le
  have hv : ∀ k, 𝒜 k ≠ 0 → height k ≤ 3*b := fun _ hk => (high_active s hk).2.1
  have hl : |line M ψ 𝒜 𝓛| ≤ 𝚪 := by
    refine (left hψ he hh s.pos s.layer s.frame hm zero_le_one ha
      (fun _ hk => (high_active s hk).1) ?_ (unit_abs (high_unit s))
      (low_edge s _).1 (low_edge s _).2).trans ?_
    · intro i k hk
      by_contra hn
      exact hk (by simp [edge,cut,show k ∉ shell L (b/2) by
        rw [shell_iff];linarith only [hn,hs]])
    simpa only [one_mul,mul_one] using cost_shift (N:=N) s hx hh
  have hr : |line M ψ 𝒜 (𝓓-𝓛)| ≤ 4*𝚪 := by
    refine (right hψ he hh (by positivity : 0 < b/2) s.layer s.frame hm
      zero_le_one (by norm_num : (0:ℝ) ≤ 2) hv
      (fun i _ hk => remove_low (t:=b/2) (f:=𝓓 i) hk) (unit_abs (high_unit s))
      (high_edge s _).1 (high_edge s _).2).trans_eq (by ring)
  have hd : line M ψ 𝒜 (𝓓-𝓛) = line M ψ 𝒜 𝓓 - line M ψ 𝒜 𝓛 :=
    Canopy.line_sub ..
  rw [hd] at hr
  linarith only [from_diff hr hl]

end Cedar
end Moat
