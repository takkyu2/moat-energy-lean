module

public import Moat.HawthornBuild
public import Moat.HempTransport

/-! # The exact transport term and its local mass normalization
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

local notation "𝒉" => (√(Dahlia.density w z))
local notation "𝒵" => (Dill.total 𝒬)
local notation "𝜆" => (11000000/(w^2*𝑽))
local notation "𝒢" => Fennel.penalty C R
local notation "𝖂" => ((1/𝒵/𝒉)^2 * (4^8 * ((4^12*C^2)*𝜆^2)))

local notation "𝔎" => (gain C R δ / 𝑽^2)
local notation "𝓧" => (Fennel.cap L w (gain C R δ / 𝑽^2))
local notation "𝓡" => (10*C)
local notation "𝒑" => Saffron.Path Step
local notation "𝓩" => Fennel.nearby 𝑺 𝑩 θ o

local notation "𝔅" => (packet 𝑺 𝑩 θ o w 𝜇 𝒬 𝒟)
local notation "𝖕" => (fun y => 𝔅 (ρ y) (χ y) (ν y) (z,m))

local notation "𝔃" => (fun y => 𝒄 y*𝖕 y)

local notation "𝓊" => (Fennel.quota (10*C) (gain C R δ)*w)

local notation "𝒌" => (last (L:=L))
local notation "𝒍" => (Tray.kp (L:=L))
local notation "𝒗" => (Tray.kq (L:=L))

local notation "𝑨" => (packet S b θ o w μ W F)
local notation "𝔗" => (Fennel.prune S b θ o T)
local notation "𝑻" => (Fennel.pass μ W F (Fennel.prune S b θ o T))
local notation "𝑮" => (((4*a:ℝ):ℂ)⁻¹)

open Moat.Mirror Moat.LocalTest Moat.Guard
variable {I : Type} [Fintype I] {i : I}
local notation "𝑬" => Wave (Space I (Site L))
variable {Q : Site L → Site L × Axial.Label L → Wave (Space I (Site L))}
local notation "𝑼" => Fennel.output a μ W F (Aster.window Z b θ o) Q
local notation "𝑹" => Fennel.signal r i S Z b θ o Q

theorem attach {U : 𝑲 → 𝑲 → 𝑲 → 𝑬} (hw : 0 < w)
    (hu : 𝑹 = fun z K m => fourier (fun x => U z x m) K) :
    Skein.build (table σ 𝑨) (feed a w U) =
      Skein.bulk (PairLog.coefficient σ (Hemp.send r i S 𝑼)) := by
  rw [build (S:=S) (b:=b) (θ:=θ) (o:=o) hw hu,Fennel.pruned]
  congr 2
  funext k u v
  simp only [Hemp.send,Pi.neg_apply,Pi.smul_apply,Fennel.transport,neg_smul,neg_neg]

variable {B₀ : Type} [Fintype B₀]

omit [Fintype B₀] in
theorem raw (a w : ℝ) (U : 𝑲 → 𝑲 → 𝑲 → Wave B₀) :
    Skein.raw (feed a w U) = ‖(((4*a:ℝ):ℂ)⁻¹)‖^2 * Skein.raw (Dahlia.bundle w U) := by
  simp only [Skein.raw,feed,norm_smul,mul_pow,mul_sum]

theorem moments (a w d : ℝ) (H : 𝑲 → B₀ → ℂ) (U : 𝑲 → 𝑲 → 𝑲 → Wave B₀) :
    Skein.single d H (feed a w U) + Skein.pair d H (feed a w U) =
      ‖(((4*a:ℝ):ℂ)⁻¹)‖^2 * (Skein.single d H (Dahlia.bundle w U) +
        Skein.pair d H (Dahlia.bundle w U)) := by
  simp only [Skein.single,Skein.pair,feed,localMass,twice,map_smul,norm_smul,
    mul_pow,mul_add,mul_sum]

end Hawthorn
end Moat
