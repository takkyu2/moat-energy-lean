module

public import Moat.KelpProp
public import Moat.KelpFiber
public import Moat.SaffronControl
public import Moat.ChiveBlocks
public import Moat.ChiveThree

/-! # A fixed-total-momentum block norm for the full quartet symbol
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Kelp

open Moat.Chords Moat.Spectral Moat.Atlas Moat.Saffron
open Moat.Tray (Ball Sq)
variable {L : ℕ} [NeZero L] {k u l v m P K z : Site L} {o : Bool}
    {C D w t r a b h θ δ x₀ α B σ R e d : ℝ} {n : ℕ}
    {W X S Z : Finset (Site L)} {μ : Site L → ℝ}
    {β : Transfer.Point → ℝ} {F : Site L → Site L → Site L → ℝ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
local notation "𝑲" => Site L
local notation "𝑽" => volume L
local notation "𝑱" => Axial.Label L
local notation "𝑿" => Verbena.Index L
local notation "𝑬" => Verbena.Step
local notation "𝜇" => Fennel.kernel L w
variable {ρ χ τ ν : Verbena.Index L → Site L} {x y : Verbena.Index L}
    {H : Axial.Label L → Site L → ℝ}
set_option maxHeartbeats 900000
set_option exponentiation.threshold 6000

open Moat.Verbena (last)
local notation "𝑫" => (fun m => Dill.blend (Cloud.part L t) 12 (Dill.raw C w θ β o m))
local notation "𝑨" => (𝑲 × 𝑱)
variable {Q : Site L → Site L × Axial.Label L → E}

variable {A : Family L} {G : Verbena.Index L → Site L → ℝ}
local notation "𝒀" => Skein.Index L
local notation "𝝨" => (fun x : 𝑿 => Ginkgo.square (last x) (second x) (third x) (fourth x))

local notation "𝒂" => (3*(L:ℝ)*𝑽)
local notation "𝑴" => (fun z : 𝑿 => max (σ^2) (𝝨 z))
local notation "𝒅" => (fun y j => arrange A y (m,j))

variable {M : ℝ}

def price (L n : ℕ) (B D M : ℝ) :=
  (9^n*(12*D))*(charge L n B*(9^n*(12*M)))

theorem bound (hd : 0 < d) (hs : step L ≤ d) (hσ : 0 < σ)
    (hs' : step L/d ≤ σ) (ht : 32*n*step L ≤ σ)
    (hc : ∀ K k u i, A K k u i ≠ 0 → σ ≤ height u)
    (hm : ∀ x m, At 𝑬 d (Ball B) n (fun y j => arrange A y (m,j)) x)
    (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hr : ∀ K k u, (∑ m, gate A K m k u) ≤ D)
    (hl : ∀ K m, (∑ k, ∑ u, (∑ l, Ginkgo.prop σ k u l (K-(k+u)-l))*gate A K m k u) ≤ M) :
    Verbena.Wide d (price L n B D M) n (table σ A) := by
  have hp := Tray.premium_pos n
  have hb := ball_pos (hm 0 0)
  have ha : 0 ≤ charge L n B := by unfold charge;positivity
  have h₀ (K m : 𝑲) : (∑ z : 𝒀, mass σ A (K,z) m) ≤ 12*M := by
    rw [fiber]
    exact mul_le_mul_of_nonneg_left (hl K m) (by norm_num)
  refine Saffron.blocks (V:=symbol σ A) (P:=Allow σ B A n)
    (fun x m => column hd hs hσ hs' ht hc (hm x m)) ?_
  intro K U hU
  let f (z : 𝒀) := expand (flare A) n (K,z)
  let T (z : 𝒀) := univ.filter fun i => 1 ≤ f z i
  refine Chive.blocks (B:=9^n*(12*D)) (D:=charge L n B*(9^n*(12*M)))
    T ?_ ?_ (by positivity) (by positivity) ?_
  · intro z m j hj
    refine mem_filter.mpr ⟨mem_univ _, (hU z m).2 ?_⟩
    intro he
    exact hj (by rw [show U z (m,j) = 0 from congrFun he j,Complex.ofReal_zero])
  · intro z
    refine le_trans ?_ (expand_row (count hr) n (K,z))
    calc
      _ = ∑ _ ∈ T z, (1:ℝ) := by simp
      _ ≤ ∑ i ∈ T z, f z i := sum_le_sum fun i hi => (mem_filter.mp hi).2
      _ ≤ ∑ i, f z i := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        fun i _ _ => expand_pos (flare_pos A) n (K,z) i
  intro m
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (expand_column h₀ n K m) ha)
  rw [mul_sum]
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact sum_le_sum fun z _ => (hU z m).1

end Kelp
end Moat
