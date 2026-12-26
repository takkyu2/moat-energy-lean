module

public import Moat.ShellPacket

/-! # Pair normalization and broad smearing from two contour frames
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace LogShell

open Moat.Weave Moat.Duet
variable {B N : ℕ} [NeZero B] {Q p q k : Site B} {A T : Kernel B}
    {f b : Site B → ℝ} {P H w x y t a d E : ℝ}

open Scatter Atlas
variable {r K δ C ε U h D L M I W : ℝ}

local notation "Ω" => Duet.tip B
local notation "πₛ" => prob (B:=B) C U h D
local notation "Tₛ" => Weave.kernel Ω t b f πₛ

open Tube Contour
variable {β m F A₀ : ℝ}

theorem tubes (s : Tube.Frame B β K r ε C w) (s' : Tube.Frame B β K r ε C W)
    (sc : Scatter.Range B r K (margin β) C ε (C*w) h D)
    (hr : 1/2 ≤ r) (hK : r*π ≤ ∫ z in Atlas.cut K, Atlas.profile z)
    (hβ : r*phaseI ≤ π * ∑ e : Arc, ∫ z in core β, integrand e z)
    (hL : r*L ≤ 2*log (r^2*D/h)) (hl : 4*π ≤ r^4*L)
    (ht : 0 ≤ t) (ht' : t^2 = N*L*w^2) (hW : C*W ≤ h)
    (hF : Scatter.ceiling (margin β)/(w*retainI r) ≤ F)
    (hm : Tube.coeff (margin β) C (retainI r)/W ≤ M)
    (h₁ : M ≤ A₀) (h₂ : F ≤ A₀) (h₃ : 4/h^2 ≤ A₀) :
    ∃ (f : Site B → ℝ) (T : Kernel B), (∀ p, f (-p) = f p) ∧ (∑ p, f p = t^2) ∧
      Full Ω T ∧ located Ω h D T ∧
      first f ≤ t^4*F ∧
      second T ≤ sizeBound t (t^4*F) M (4/h^2) ∧
      first (Moss.absolute T) ≤ 144*A₀*t^6 ∧
      first (Duet.residual t f T) ≤ 24*M*t^6 ∧
      joint Ω N f T ≤ t^4*(N*w^2/r^4)/(w*retainI r) + 6*(M*(t^6*(4*cap C))) ∧
      joint Ω N (push f) (lift Ω T) ≤ cap C * D^2 * joint Ω N f T := by
  have hi := retainI_pos s.rho
  have hv := s'.total hK hβ
  have hn := s.pos
  have hc := s.mpos
  have hw := s'.thickness
  have hcol := colWidth_pos hn hc
  have h₀ := volume_pos B
  have hb : (0:ℝ) < B := by exact_mod_cast NeZero.pos B
  let b₀ := scaled 1 (Scatter.weight (B:=B) (margin β) (C*W) W)
  have hsum : ∑ p, b₀ p = 1 := by
    simpa using scaled_sum 1 (lt_of_lt_of_le (mul_pos h₀ (mul_pos hw hi)) hv)
  have hcap (p) : b₀ p ≤ M/volume B :=
    (capped_normalized hn hw hi hv p).trans
      (div_le_div_of_nonneg_right ((large_cap hn hc hi hw).trans hm) h₀.le)
  have hb₀ (p) (hp : b₀ p ≠ 0) : Low (margin β) h p :=
    let he := support (scaled_support hp)
    ⟨he.1,he.2.trans hW⟩
  have hs := (small_cap B hn hc hi hw ((le_mul_of_one_le_left hw.le s.wide).trans hW)).trans
    (div_le_div_of_nonneg_right hm h₀.le)
  exact packet sc hr hK hL hl ht ht' s.thickness hi (s.total hK hβ) hF
    (scaled_pos _ (positive _ _ _)) hsum hcap hb₀ (by positivity) hs (s.column hi)
    h₁ h₂ h₃

end LogShell
end Moat
