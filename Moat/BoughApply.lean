module

public import Moat.BoughNumber
public import Moat.BoughRoots
public import Moat.BoughTrial
public import Moat.PlumePair

/-! # Putting the three scalar radii into the canonical trial
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Bough
open Ruler LogShell
variable {N L R : ℕ} {x y β Z M : ℝ} {s : Ruler.Base N x y}
local notation "𝒘" => (x^800/y)
local notation "𝒕" => ((1+x)*x^800)
local notation "𝒏" => (x^1600)
local notation "𝒂" => (1/y^10)
local notation "𝑯" => (𝒘*y^40)
local notation "𝝆" => (𝒘*y^70)
local notation "𝒉" => (𝒘*y^500)
local notation "𝑫" => (1/y^60)
local notation "𝑪" => (y^20)
local notation "𝜺" => (1/y^4)
local notation "𝜼" => (1/y)
local notation "𝒖" => (x^20)
local notation "𝒓" => (LogShell.ratio y)
local notation "𝑬" => (𝒕^2*𝒘^3)
local notation "𝑮" => (𝒕^4*𝒘)
set_option exponentiation.threshold 5000
set_option maxHeartbeats 800000
variable {D G H J v k : ℝ}
local notation "𝑨" => (x^1190)
local notation "𝑶" => (Duet.overhead L 𝑨)
local notation "𝑸" => (x^1999)
local notation "𝒆" => (x^2006)
local notation "𝑰" => Contour.phaseI
open Mosaic.Ramp

variable [NeZero L] {T : Duet.Kernel L} {f : Site L → ℝ}
local notation "𝑺" => Duet.tip L
local notation "𝑴" => TripleSquare.weight 𝑺 (Tiles.mass 𝒘) T
local notation "𝑭" => Duet.first (Duet.residual 𝒕 f T)
local notation "𝑷" => Duet.expense 𝑺 f T
local notation "𝑯₀" => Duet.expense 𝑺 (Duet.push f) (Duet.lift 𝑺 T)
local notation "𝑿" => Larch.total 𝑺 𝒘 v 𝒕 f T
local notation "𝑸₁" => ((2560*M+1)/y*𝑬)
local notation "𝑸₂" => ((2560*M+2+v)/y*𝑬)
namespace Room
variable (m : Room s L R β Z)
include m

theorem apply_trial (ht : Pollen.active 𝑺 𝒂 T) (hf : Duet.Full 𝑺 T)
    (hm : 𝑴 ≤ M*𝑬) (hy : M ≤ y)
    (hn : Duet.second T ≤ 6*M/𝒂*(𝒕^2*𝒘))
    (he : ∀ p, f (-p) = f p) (hw : ∑ p, f p = 𝒕^2)
    (hp : Duet.first f ≤ y*𝒕^4/(𝒘*𝒂))
    (hv : 0 < v) (hv' : v⁻¹ ≤ y) (hs : 𝑿 ≤ y^6*𝑬) (hh : 𝑯₀ ≤ k*𝑬) :
    let C := 𝑷 + 𝑴 + 𝑸₁ + 𝑬/y
    let D := 𝑭 + 𝑬/y + 𝑬/y
    let J := (128*(k+1)+1)*𝑬
    reduced (.finite v hv) 𝒏 ≤ C + v/2*D ∧
      ∀ c : ℝ, 0 < c → reduced .hard 𝒏 ≤ C + J/c + (9+c)*D := by
  have hx := s.xpos
  have hy' := s.pos
  have hE := (core s).pos
  have hl : 0 ≤ 𝑷 := nonnegative ..
  have hj : 0 ≤ 𝑴 := TripleSquare.positive _ (Plume.positive _) _
  have hc : 0 ≤ 𝑭 := TripleSquare.first_ge _
  have hu : 0 ≤ 𝑯₀ := nonnegative ..
  have hM := nonneg_of_mul_nonneg_left (hj.trans hm) hE
  have hX : 𝑷+𝑴 ≤ y^6*𝑬 :=
    (le_add_of_nonneg_right (mul_nonneg (by positivity : 0 ≤ v/2) hc)).trans hs
  have hY : 𝑭 ≤ 2*y*(y^6*𝑬) := by
    have hr : v/2*𝑭 ≤ y^6*𝑬 := (le_add_of_nonneg_left (add_nonneg hl hj)).trans hs
    have hi := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 2*v⁻¹)
    rw [show 2*v⁻¹*(v/2*𝑭) = 𝑭 by field_simp] at hi
    exact hi.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hv' (by norm_num)) (by positivity))
  have hk := (le_add_of_nonneg_right hj).trans hX
  have hD := contact_radius s hY
  have hG := energy_radius s hX hy
  have hD' := Real.sqrt_nonneg (𝑭 + 𝑬/y)
  have hG' := Real.sqrt_nonneg (𝑷 + 𝑴 + 𝑸₁)
  have hH' := Real.sqrt_nonneg (𝑯₀ + 𝑬/y)
  have hD₂ := sq_sqrt (show 0 ≤ 𝑭 + 𝑬/y by positivity)
  have hG₂ := sq_sqrt (show 0 ≤ 𝑷 + 𝑴 + 𝑸₁ by positivity)
  have hH₂ := sq_sqrt (show 0 ≤ 𝑯₀ + 𝑬/y by positivity)
  obtain ⟨h₁,h₂⟩ := m.trial ht hf hm hy hn hk he hw hp
    hD₂.ge hD' hG₂.ge hG' hH₂.ge hH'
  have h₃ := m.speed hG hG'
  have h₄ := m.loss hD hD'
  have h₅ := m.bend hH'
  rw [hG₂] at h₃
  rw [hD₂] at h₄
  rw [hH₂] at h₅
  have hn' := (le_add_of_nonneg_right (pow_nonneg hx.le 1601)).trans m.count
  exact ⟨(h₂ v hv hn').trans (add_le_add h₃ (mul_le_mul_of_nonneg_left h₄ (by positivity))),
    fun c h => (h₁ c h (m.mass hD hD')).trans
      (add_le_add (add_le_add h₃ (div_le_div_of_nonneg_right
        (h₅.trans (wall s hh)) h.le)) (mul_le_mul_of_nonneg_left h₄ (by positivity)))⟩

end Room

end Bough
end Moat
