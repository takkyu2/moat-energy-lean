module

public import Moat.MirrorIdle

/-! # A contractive pair witness with a simultaneous kinetic budget and a free channel
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Mirror
open Color
variable {X I : Type} [Fintype X] [Fintype I] [Nonempty I] {r s t : ℝ}

open Moat.Spectral Moat.Screen
variable {L : ℕ} [NeZero L] {J K : Type} [Fintype J] [Fintype K]
    {ψ : Wave (Site L)}

open LocalTest Guard Valve Moat.Dual
variable {i j k : I} {a b c D : ℝ} {P : Site L → Site L → ℝ}
    {p q : Site L → ℝ}


def channel (r : ℝ) (i : I) (p : Site L → ℝ) (y : Site L) :=
  privateMode r i (packet p y)

def witness (P : Site L → Site L → ℝ) (r : ℝ) (i j k : I) (p q : Site L → ℝ)
    (ha : 0 < a) (hc : 0 < c) :=
  Valve.read P (channel r i p) (channel r j q) (channel r k p) ha hc

def price (P : Site L → Site L → ℝ) (r : ℝ) (i j k : I) (p q : Site L → ℝ)
    (ha : 0 < a) (hc : 0 < c) (v : Wave (Site L)) :=
  Valve.cost P (channel r i p) (channel r j q) (channel r k p) ha hc (record I r v)

omit [Nonempty I] in
theorem witness_idle (P : Site L → Site L → ℝ) (r : ℝ) (i j k : I)
    (p q : Site L → ℝ) (ha : 0 < a) (hc : 0 < c) (y : Site L) :
    idle r (witness P r i j k p q ha hc y) := by
  refine (idle_gate (F:=window _ (channel r i p)) (G:=window _ (channel r j q))
    (fun z => (conceal r i (packet p z)).scale _) (fun z => (conceal r j (packet q z)).scale _)
    ha).comp ((conceal r k (packet p y)).seed hc)

theorem channel_mass (hr : 1 < r) (i : I) (p : Site L → ℝ) (v : Wave (Site L)) :
    localMass (channel r i p) (record I r v) = Spectral.mass v p := by
  rw [←packet_mass]
  simp only [localMass,channel,private_lower hr,preserve I hr]

theorem channel_cap (hr : 1 < r) (i : I) (p : Site L → ℝ) (y : Site L) :
    weight (channel r i p y) ≤ fee I r * (area p / volume L) := by
  rw [channel,private_weight hr]
  exact mul_le_mul_of_nonneg_left (packet_weight ..) (fee_pos I hr).le

theorem modes (hr : 1 < r) (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (hf : fee I r * (area p / volume L) ≤ c) (q : Site L → ℝ) :
    Modes (channel r i p) (channel r j q) (channel r k p) c :=
  ⟨fun _ _ => separate hij r _ _,fun _ _ => separate hki r _ _,fun _ _ => separate hkj r _ _,
   fun _ => (channel_cap hr i _ _).trans hf,fun _ => (channel_cap hr k _ _).trans hf⟩

theorem measured (hr : 1 < r) (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (hp : Mesh P b D) (ha : 0 < a) (hc : 0 < c) (ht : c ≤ a)
    (hf : fee I r * (area p / volume L) ≤ c) (q : Site L → ℝ) (hv : ‖ψ‖ = 1) :
    Limited (tag r (witness P r i j k p q ha hc)) 1 ∧
    3*Spectral.mass ψ p ≤
      4*bill (Spectral.atom ψ (tag r (witness P r i j k p q ha hc))) (rank p p) +
      volume L*(a+12*c) + 4*D^4*Spectral.mass ψ q ∧
    4*a*price P r i j k p q ha hc ψ ≤ volume L*a+Spectral.mass ψ p+Spectral.mass ψ q := by
  have h := modes hr hij hki hkj hf q
  have he (y : Site L) :
      lower (channel r k p y) (record I r ψ) = lower (channel r i p y) (record I r ψ) := by
    simp only [channel,private_lower hr]
  refine ⟨limited hr (witness_idle P r i j k p q ha hc) (fun x w => (h.bounded P ha hc x w).trans_eq (one_mul _).symm),?_⟩
  rw [packet_pair hr k]
  have hw := h.capture hp ha hc ht he
  have hb := h.payment hp.toKernel ha hc (record I r ψ)
  simp only [preserve I hr,hv,one_pow,mul_one,card_site,Nat.cast_pow,channel_mass hr] at hw hb
  exact ⟨hw,hb⟩

end Mirror
end Moat
