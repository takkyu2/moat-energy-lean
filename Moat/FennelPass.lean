module

public import Moat.FennelGate
public import Moat.LinenMove

/-! # Exact displacement average on the returned comparison field
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Fennel
open Moat.Chords Moat.Shear Moat.Tray Moat.Pane Moat.Spectral
variable {L : ℕ} [NeZero L] {k u v m z l j K p q : Site L} {o : Bool}
    {C D w t r a b h θ δ τ x α B σ H R e d : ℝ} {n : ℕ}
    {W X S Z : Finset (Site L)} {μ : Site L → ℝ}
    {β : Transfer.Point → ℝ} {F : Site L → Site L → Site L → ℝ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {Y : Site L → E} {T : Site L → Site L → Site L → E}
local notation "𝑲" => Site L
local notation "𝑽" => volume L
local notation "𝑱" => Axial.Label L
set_option maxHeartbeats 800000
set_option exponentiation.threshold 6000

local notation "𝒦" => (k+u+v)
local notation "𝓕" => (Dahlia.model b h o W Y)

local notation "𝓜" => (prune S b θ o (Dahlia.model b h o W Y))
local notation "𝓓" => (fun m => Dill.blend X n (Dill.raw C w θ β o m))
local notation "𝒟" => (Dill.sample w β o (Hyssop.sign o 𝒦) (k-𝒦) u)

def pass (μ : 𝑲 → ℝ) (W : Finset 𝑲) (F : 𝑲 → 𝑲 → 𝑲 → ℝ) (T : 𝑲 → 𝑲 → 𝑲 → E)
    (k u v : 𝑲) :=
  ∑ m, ((F m k u/Dill.total W:ℝ):ℂ) • ∑ z, (μ (u+v-z):ℂ) • T z (k+u+v) m

def mean (W : Finset 𝑲) (F : 𝑲 → 𝑲 → 𝑲 → ℝ) (K k u : 𝑲) :=
  ∑ m, Dill.ratio W K m * F m k u

theorem on_model (hμ : Law w μ) (hW : Frame (δ*w) W)
    (h₀ : w + 2*(9*(C*w)+14*(δ*w)) ≤ b)
    (hb : 0 < b) (hh : b ≤ h)
    (hf : ∀ m, F m k u ≠ 0 → Dill.Zone C w θ o m k u) :
    pass μ W F 𝓜 k u v = (mean W F 𝒦 k u:ℂ) • fourier Y 𝒦 := by
  rw [pass,mean,Complex.ofReal_sum,sum_smul]
  refine sum_congr rfl fun m _ => ?_
  by_cases hm : F m k u = 0
  · simp [hm]
  have he (z : 𝑲) : (μ (u+v-z):ℂ) • 𝓜 z 𝒦 m =
      (μ (u+v-z):ℂ) • (Axial.entry W m 𝒦:ℂ) • fourier Y 𝒦 := by
    by_cases hz : μ (u+v-z) = 0
    · simp [hz]
    rw [plain hμ hW h₀ hb hh (hf m hm) hz S]
  rw [sum_congr rfl (fun z _ => he z),←sum_smul,←Complex.ofReal_sum,
    Linen.partition hμ.sum,Complex.ofReal_one,one_smul,smul_smul]
  congr 1
  simp only [Dill.ratio,Complex.ofReal_mul,Complex.ofReal_div]
  ring

theorem subtract (μ : 𝑲 → ℝ) (W : Finset 𝑲) (F : 𝑲 → 𝑲 → 𝑲 → ℝ)
    (T U : 𝑲 → 𝑲 → 𝑲 → E) :
    pass μ W F (T-U) = pass μ W F T - pass μ W F U := by
  funext k u v
  simp only [pass,Pi.sub_apply,smul_sub,sum_sub_distrib]

end Fennel
end Moat
