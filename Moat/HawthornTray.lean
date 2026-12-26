module

public import Moat.SaffronPropagate
public import Moat.SaffronControl
public import Moat.FennelMatrix

/-! # Transferring trimer derivative estimates to the general difference calculus
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Hawthorn
open Moat.Chords Moat.Shear Moat.Spectral Moat.Pane Moat.Atlas
open Moat.Saffron
open Moat.Tray (Sq Ball)
open Moat.Skein (Index Step last)
open Moat.PairLog (propagator sumSq)
variable {L : ℕ} [NeZero L] {k u v m z l j K p q : Site L} {o : Bool}
    {C D w t r a b h θ δ τ α B σ H R e d : ℝ} {n : ℕ}
    {W X S Z : Finset (Site L)} {μ : Site L → ℝ}
    {β : Transfer.Point → ℝ} {F : Site L → Site L → Site L → ℝ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {Y : Site L → E} {T : Site L → Site L → Site L → E}
local notation "𝑲" => Site L
local notation "𝑽" => volume L
local notation "𝑱" => Axial.Label L
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 6000

variable {x y : Index L} {ρ χ ν : Index L → Site L}
local notation "𝑿" => (Cloud.part L t)
local notation "𝒬" => (Cloud.pieces L (δ*w))
local notation "𝜇" => Fennel.kernel L w
local notation "𝑺" => (edges L (16*e^2) h)
local notation "𝑩" => (R*w)
local notation "𝛎" => (Dahlia.density w)
local notation "𝒜" => (1/(2*C))
local notation "𝒟" => (fun m => Dill.blend (Cloud.part L t) 12 (Dill.raw C w θ β o m))
local notation "𝑺₀" => (fun y : Index L => sumSq (last y) (Tray.kp y) (Tray.kq y))
local notation "𝑷" => (fun y : Index L => propagator σ (last y) (Tray.kp y) (Tray.kq y))
local notation "𝒄" => (fun y : Index L => g (momentum (last y))/𝑽 * 𝑷 y)
local notation "𝑿₀" => (𝑲 × 𝑲)

theorem lift_at {P : ℝ → Prop} {f : Index L → ℝ} (h : Tray.At d P n f x) :
    At Step d P n f x := by
  induction n generalizing x f with
  | zero => exact h
  | succ n ih =>
    exact ⟨ih h.drop,fun u hu => ⟨ih (h.walk hu),ih (h.diff hu)⟩⟩

omit [NeZero L] in
theorem reach (h : Reach Step n x y) : Tray.Reach n x y := by
  induction n generalizing x with
  | zero => exact h
  | succ n ih =>
    rcases h with h|⟨u,hu,h⟩
    · exact Or.inl (ih h)
    exact Or.inr ⟨u,hu,ih h⟩

theorem prop (hs : 32*n*step L ≤ σ) (hy : Reach Step n x y)
    (hl : σ^2 ≤ 𝑺₀ y) (hσ : 0 < σ) : 𝑷 x ≤ 3*𝑷 y := by
  have he := (Tray.compare hs (reach hy)).2
  have ht : 0 < max (σ^2) (𝑺₀ x) := (sq_pos_of_pos hσ).trans_le (le_max_left ..)
  have hp := (sq_pos_of_pos hσ).trans_le hl
  dsimp only [propagator]
  dsimp only at hl ht hp
  rw [max_eq_right hl,←one_div,←div_eq_mul_inv,div_le_div_iff₀ ht hp]
  change 𝑺₀ y ≤ 2*𝑺₀ x + σ^2/8 at he
  linarith only [he,le_max_left (σ^2) (𝑺₀ x),le_max_right (σ^2) (𝑺₀ x),ht]

theorem carry {f : Index L → ℝ} (hd : 0 < d) (hs : step L ≤ d)
    (hσ : step L/d ≤ σ) (ht : 32*n*step L ≤ σ)
    (hc : ∀ y, f y ≠ 0 → σ^2 ≤ 𝑺₀ y) (hf : At Step d (Sq B) n f x) :
    At Step d (Sq (Tray.premium n*B/𝑽^2 * 𝑷 x)) n (fun y => 𝒄 y * f y) x := by
  by_cases hl : ∃ y, Reach Step n x y ∧ f y ≠ 0
  · obtain ⟨y,hy,he⟩ := hl
    have h₁ := lift_at (Tray.factor hd hs hσ ht (reach hy) (hc y he))
    refine (((h₁.times hf).scale (1/𝑽)).sq_up ?_).congr ?_
    · exact le_of_eq (by simp only [Tray.premium,Tray.levelSq,propagator,Tray.kp,Tray.kq];ring)
    intro y _
    by_cases hm : f y = 0
    · simp [hm]
    have hc' := hc y hm
    dsimp only at hc'
    simp only [Tray.dispersion,propagator,max_eq_right hc']
    ring
  have hb := sq_pos' hf
  have hp := Tray.premium_pos n
  refine At.vanish ?_ ?_ d
  · unfold Sq propagator sumSq
    rw [zero_pow (by decide : 2 ≠ 0)]
    positivity
  intro y hy
  have hm : f y = 0 := by by_contra hn;exact hl ⟨y,hy,hn⟩
  rw [hm,mul_zero]

end Hawthorn
end Moat
