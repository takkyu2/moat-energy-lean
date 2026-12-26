module

public import Moat.SeaweedResponse
public import Moat.NettlePair

/-! # Sharp contact duality with an approximate record field
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Seaweed
open Moat.Crush Moat.Truncated
variable {L N M : ℕ} [NeZero L] {u : Repulsion} {ψ φ : Wave (Site L)}
    {a b μ : ℝ} {j : Occ (Site L)} {x : Site L}
local notation "𝑲" => Site L
local notation "𝑿" => Wave (Site L)
local notation "𝑽" => volume L
open Moat.Mirror Moat.Aegis
variable {I : Type} [Fintype I] [Nonempty I] {r A B E : ℝ}
    {F : Finset (Site L)} {D : Site L → Wave (Site L)}
local notation "𝒀" => Wave (Space I 𝑲)
variable {W : Site L → Wave (Space I (Site L))}
local notation "𝔅" => (∑ x, ‖D x‖^2)
local notation "𝔇" => (fun x => record I r (D x))
local notation "𝑯₀" => main I r (∅ : Finset 𝑲)
local notation "𝑹" => record I r
open Moat.Nettle Moat.Chords
variable {Z U : Site L → Wave (Space I (Site L))} {S : Finset (Site L)} {G H R T : ℝ}
set_option maxHeartbeats 700000
def surcharge (r A T E : ℝ) :=
  (√A + √(r-1)*√(2*T+18*E) + √T)^2

def amount (r b A T E : ℝ) := E + surcharge r A T E / b

theorem mono {A' T' E' : ℝ} (hb : 0 < b) (hA : A ≤ A') (hT : T ≤ T') (hE : E ≤ E') :
    amount r b A T E ≤ amount r b A' T' E' := by
  unfold amount surcharge
  gcongr

theorem dual (hr : 1 < r) (ha : 0 ≤ a) (hb : 0 < b)
    (he : PairLog.expense a W ≤ E) (ht : Nettle.Localized S D)
    (hs : ∀ x ∈ S, Z x = 0)
    (hw : ∑ x, ‖lower (𝑯₀ x) (Z x)‖^2 ≤ A)
    (hu : ∑ x, ‖U x-Z x‖^2 ≤ G)
    (hd : ∑ x, ‖response F W x-U x‖^2 ≤ H) (φ : 𝑿) :
    |∑ k, (⟪W k,(g (momentum k):ℂ) • Rowan.selected I r F φ k⟫_ℂ).re| ≤
      √(amount r b A (2*H+2*G) E)*√(Nettle.expense b φ D) := by
  have hh := together hd hu
  have hz := mass ha he hh
  have hp := Nettle.paired hr ht hs hw hz hh
  refine Nettle.dual hr ha hb he (A:=surcharge r A (2*H+2*G) E) (sq_nonneg _) ?_ φ
  rw [surcharge,Real.sqrt_sq (by positivity)]
  exact hp

end Seaweed
end Moat
