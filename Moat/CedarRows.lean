module

public import Moat.CedarApprox

/-! # Width and size of a shifted front on each angular band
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

variable {G : Site L → ℝ}

theorem front_size (_hr : Frame r Z) (hg : UnitMask G) (i k : Site L) :
    |Screen.front Z G i k| ≤ 1/√(Z.card:ℝ) := by
  rw [Screen.front,←Pane.kernel,abs_div,abs_of_nonneg (sqrt_nonneg _),abs_mul]
  exact div_le_div_of_nonneg_right
    ((mul_le_of_le_one_right (abs_nonneg _) ((abs_of_nonneg (hg k).1).trans_le
      (hg k).2)).trans (limits Z _)) (sqrt_nonneg _)

theorem live (hr : Frame r Z) (he : Screen.front Z G i k ≠ 0) :
    gap k i ≤ 14*r :=
  hr.live (fun hh => he (by rw [Screen.front,←Pane.kernel,hh,zero_mul,zero_div]))

theorem front_move (hz : Frame r Z) (hτ : r ≤ τ) (o : Bool) (i k p : Site L) :
    |Screen.front Z (outer τ o) i k-Screen.front Z (outer τ o) i p| ≤
      (1100*gap k p/r)/√(Z.card:ℝ) := by
  have he := outer_unit (hz.1.trans_le hτ) o p
  change |Pane.kernel Z (k-i)*outer τ o k/√(Z.card:ℝ) -
    Pane.kernel Z (p-i)*outer τ o p/√(Z.card:ℝ)| ≤ _
  rw [←sub_div,abs_div,
    abs_of_nonneg (sqrt_nonneg _)]
  refine div_le_div_of_nonneg_right ?_ (sqrt_nonneg _)
  refine (abs_sub_le _ (Pane.kernel Z (k-i)*outer τ o p) _).trans ?_
  rw [←mul_sub,←sub_mul,abs_mul,abs_mul]
  refine (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (limits _ _)).trans
    (outer_lip hz.1 hτ _ _ _)) ((mul_le_of_le_one_right (abs_nonneg _)
      ((abs_of_nonneg he.1).trans_le he.2)).trans (hz.lip ..))).trans ?_
  rw [←add_div]
  apply div_le_div_of_nonneg_right _ hz.1.le
  simp only [sub_eq_add_neg]
  linarith only [gap_shift k p (-i),gap_nonneg k p]

include s

theorem original (i k : Site L) (o : Bool) :
    |front L r τ b o i k| ≤ 1/√((𝒵).card:ℝ) := by
  simp only [front_eq,cut]
  split
  · exact front_size s.frame (outer_unit (s.frame.1.trans_le s.side) o) i k
  rw [abs_zero];positivity

theorem original_live (hk : 𝓕 i k ≠ 0) :
    height k ≤ b ∧ gap k i ≤ 14*r ∧ τ ≤ jac o k ∧ jac o k ≤ 8*τ := by
  simp only [front_eq,cut] at hk
  split at hk
  next hc =>
    refine ⟨(shell_iff ..).mp hc,live s.frame hk,?_⟩
    exact Fan.band_active (s.frame.1.trans_le s.side) (k:=turn o k) (fun he =>
      hk (by simp [Screen.front,outer,he]))
  contradiction

theorem smooth_live (hk : 𝓗 i k ≠ 0) :
    height k ≤ 3*b ∧ gap k i ≤ 15*r ∧ τ/2 ≤ jac o k ∧ jac o k ≤ 9*τ := by
  obtain ⟨p,hp,hh⟩ := Vane.level_at s.near hk
  obtain ⟨hb,hi,h₁,h₂⟩ := original_live s hh
  have hg := hp.trans s.delta
  have hr := s.frame.1
  refine ⟨?_,?_,?_,?_⟩ <;>
    linarith only [hg,gap_comm p k,change_g k p,gap_tri k p i,hb,hi,h₁,h₂,
      (perturb o k p).1,(perturb o p k).1,s.depth,s.bound,s.side,hr,s.pos]

theorem smooth_size (i k : Site L) (o : Bool) : |smooth L r τ b u o i k| ≤ 1/√((𝒵).card:ℝ) := by
  simpa only [smooth,sub_zero] using
    (approx (f:=front L r τ b o i) (k:=k) (a:=0) (n:=6) s.ready s.near
      (fun p _ => by simpa using original s i p o))

theorem few (k : Site L) {G : Site L → ℝ} (h : ∀ i, G i ≠ 0 → gap k i ≤ 15*r) :
    Few (10^8*(𝒵).card) G := by
  have hr := s.frame.1
  have hL : 1 ≤ r*L := s.mesh.trans (mul_le_mul_of_nonneg_right (by
    linarith only [s.pos,s.depth,s.bound]) (Nat.cast_nonneg _))
  have hd := Reed.spread s.frame hL (show r ≤ 30*r by linarith) le_rfl
    (by linarith only [s.short])
  have he : (univ.filter fun i => G i ≠ 0).card ≤ (Aperture.disk L (30*r)).card := by
    refine card_le_card_of_injOn (fun i => k-i) (fun i hi => ?_)
      (fun i _ j _ he => sub_right_inj.mp he)
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have hh := gap_shift k i (-i)
    rw [add_neg_cancel,←sub_eq_add_neg] at hh
    linarith only [hh,h i (mem_filter.mp hi).2]
  unfold Few
  refine (Nat.cast_le.mpr he).trans (hd.trans ?_)
  exact mul_le_mul_of_nonneg_right (by norm_num [Reed.price]) (by positivity)

end Cedar
end Moat
