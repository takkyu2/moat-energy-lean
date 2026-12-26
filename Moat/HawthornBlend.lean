module

public import Moat.SaffronBlend
public import Moat.FennelMatrix

/-! # Mixed derivatives of both smooth factors of the returned trimer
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

theorem kernel (hw : 0 < w) (hw' : w ≤ 1) (hd : 0 < d) (hh : 64 ≤ d*(w/100*L))
    (hp : Path Step ρ) (z : 𝑲) (x : Index L) :
    At Step d (Sq ((11000000/(w^2*𝑽))^2)) 12 (fun y => 𝜇 (ρ y-z)) x := by
  let X := Cloud.part L (w/100)
  have hx := Tray.part_pos (L:=L) (by positivity : 0 < w/100) (by linarith)
  have he : ∀ k, Fennel.kernel L w (k-z) =
      Tray.level X (fun y => Fennel.seed X (y-z)) 12 k := by
    intro k
    rw [Fennel.kernel,Tray.integrate,Tray.integrate]
    exact sum_congr rfl fun v _ => by rw [sub_add_eq_add_sub]
  rw [show (fun y => 𝜇 (ρ y-z)) = (fun y => Tray.level X (fun s => Fennel.seed X (s-z)) 12 (ρ y)) from funext fun _ => he _]
  refine regular_level (w:=w/100) (f:=fun s => Fennel.seed X (s-z))
    (by positivity) (by linarith) hd hh (fun v => ?_) hp 12 x
  exact pow_le_pow_left₀ (div_nonneg (Cloud.base_unit _ _).1 hx.le)
    (Fennel.seed_size hw hw' (v-z)) 2

theorem blend (ht : 0 < t) (ht' : t ≤ 1) (hd : 0 < d) (hh : 64 ≤ d*(t*L))
    (hb : Dill.Tame C β) (hp : Path Step ρ) (hq : Path Step χ)
    (m : 𝑲) (x : Index L) :
    At Step d (Sq (4^12*C^2)) 12 (fun y => 𝒟 m (ρ y) (χ y)) x := by
  refine Saffron.blend ht ht' hd hh (fun k u => ?_) hp hq 12 x
  unfold Dill.raw
  split
  · unfold Dill.sample
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb.bound _) 2
  simp [sq_nonneg]

end Hawthorn
end Moat
