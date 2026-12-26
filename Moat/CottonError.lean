module

public import Moat.CottonCap

/-! # Separating the regularized weight error from the ideal transfer cost
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Cotton
open Moat.Chords Moat.PairLog
variable {L : ℕ} [NeZero L] {k u v l q P : Site L}
    {r w a b c σ t τ e δ α B D C R M n : ℝ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U V W Z : Site L → Site L → E} {F G H I J : Site L → Site L → Site L → E}
    {m : Site L → Site L → ℝ}
local notation "𝑉" => volume L
local notation "𝑐" => (2/𝑉^2)
local notation "𝑲" => Site L
local notation "𝒑" => propagator σ k u v
local notation "𝒔" => sumSq k u v
set_option maxHeartbeats 800000

local notation "𝒇" => (fun k u v => change (G k u v) (triple F k u v))
local notation "𝑳" => (fun k u v => leg a k * propagator σ k u v^2)
local notation "𝑭" => (PairLog.weighted a σ)
local notation "𝓛" => (𝑉^2/2)

local notation "𝒃" => Fennel.bill σ
variable {g h i j : E}
set_option maxHeartbeats 1200000


def delta (a τ : ℝ) := 1+2/τ+54*a*(1+1/τ)

def small (a τ t : ℝ) := 2*τ+6*a*(1+1/τ)*t^2

def front (a τ : ℝ) := (1+27*a)*τ

theorem raw (hp : 1 ≤ 27*b) (hi : i ≠ 0 → 1 ≤ 3*t^2*b) (g : E) :
    ‖g‖^2 ≤ 54*(b*‖g-i‖^2)+6*t^2*(b*‖i‖^2) := by
  have hv : ‖i‖^2 ≤ 3*t^2*b*‖i‖^2 := by
    by_cases h : i = 0
    · simp [h]
    exact le_mul_of_one_le_left (sq_nonneg _) (hi h)
  have hu := le_mul_of_one_le_left (sq_nonneg ‖g-i‖) hp
  have h₀ := Skein.add_le (g-i) i
  rw [sub_add_cancel] at h₀
  linarith only [h₀,hu,hv]

theorem stability (ht : 0 < τ) (ha : 0 ≤ a) (hp : 1 ≤ 27*b)
    (hc : 0 ≤ c) (hc' : c ≤ 1) (hi : i ≠ 0 → 1 ≤ 3*t^2*b)
    (g h j : E) :
    (b+a*c)*change g h ≤ change i j*b +
      delta a τ*(b*‖g-i‖^2)+small a τ t*(b*‖i‖^2)+
      front a τ*(b*‖h‖^2)+1/τ*(b*‖h-j‖^2) := by
  have hb : 0 ≤ b := by linarith only [hp]
  have hu := mul_le_mul_of_nonneg_left (move ht g h i j) hb
  have hv := more ht ha hp hc hc' g h
  have hm := mul_le_mul_of_nonneg_left (raw hp hi g) (by positivity : 0 ≤ a*(1+1/τ))
  unfold delta small front
  linarith only [hu,hv,hm]

def strip (t : ℝ) (k u : 𝑲) := height k ≤ t ∧ height u ≤ t

def localBill (σ t : ℝ) (H : 𝑲 → 𝑲 → 𝑲 → E) :=
  total fun k u v => if strip t k u then propagator σ k u v * ‖H k u v‖^2 else 0

omit [NeZero L] in
theorem low (hσ : 0 < σ) (hσ' : σ ≤ t) (hs : strip t k u)
    (hv : height v ≤ t) : 1 ≤ 3*t^2*𝒑 := by
  have hm : 0 < max (σ^2) 𝒔 := (sq_pos_of_pos hσ).trans_le (le_max_left ..)
  rw [propagator,←div_eq_mul_inv,one_le_div hm]
  refine max_le ?_ ?_
  · linarith only [pow_le_pow_left₀ hσ.le hσ' 2,sq_nonneg t]
  unfold sumSq
  linarith only [pow_le_pow_left₀ (height_nonneg k) hs.1 2,
    pow_le_pow_left₀ (height_nonneg u) hs.2 2,pow_le_pow_left₀ (height_nonneg v) hv 2]

end Cotton
end Moat
