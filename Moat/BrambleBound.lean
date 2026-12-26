module

public import Moat.BramblePrice
public import Moat.BrambleTail

/-! # Separating the unweighted contact mass across the spectator cut
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Bramble
open Moat.Lime Moat.Chords Moat.PairLog Moat.Shear Moat.Compass
variable {L : ℕ} [NeZero L] {k l v q P : Site L}
    {r w a σ t τ e δ α B D A b ρ : ℝ}
    {E I H : Type} [Fintype I] [Fintype H] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U V : Site L → Site L → E} {m J g : Site L → Site L → ℝ}
    {W : Site L → I × H → ℝ} {Q : I → H → Site L → ℝ} {T : Skein.Input L I E}
local notation "𝑉" => volume L
local notation "𝜂" => (e*α/10^9)
local notation "𝑼" => Flux.source (Flux.collapse W Q) T
local notation "𝑱" => jacobian α 𝜂 σ

variable {Ω : Site L → Prop} {G X Y : ℝ}

local notation "𝑮" => Lime.envelope α e σ w
local notation "𝑹" => Lime.principal α e σ w
omit [InnerProductSpace ℂ E] in
theorem split (hτ : 0 < τ) (Ω : Site L → Prop)
    (hV : ∀ P v, V P v ≠ 0 → Ω v) :
    Lime.bill (fun _ _ => 1) U ≤
      Lime.bill (tail Ω (fun _ _ => 1)) U +
      (1+τ)*Lime.bill (fun _ _ => 1) V + (1+1/τ)*Lime.bill (mask Ω) (U-V) := by
  have hv := volume_pos L
  unfold bill
  rw [mul_left_comm (1+τ),mul_left_comm (1+1/τ),←mul_add,←mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [mul_sum,←sum_add_distrib]
  refine sum_le_sum fun v _ => sum_le_sum fun P _ => ?_
  by_cases hh : Ω v
  · simp only [tail,mask,ite_eq_left hh,zero_mul,one_mul,zero_add,Pi.sub_apply]
    have he : ‖U P v‖ ≤ ‖V P v‖ + ‖U P v - V P v‖ := by
      simpa only [add_sub_cancel] using norm_add_le (V P v) (U P v-V P v)
    exact (pow_le_pow_left₀ (by positivity) he 2).trans (FourLeg.young hτ ..)
  have hz : V P v = 0 := by_contra fun hn => hh (hV P v hn)
  simp [hz,tail,mask,hh]

end Bramble
end Moat
