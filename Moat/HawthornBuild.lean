module

public import Moat.HawthornMatrix
public import Moat.FennelOutput
public import Moat.FennelSum

/-! # Exact synthesis of the normalized three-leg correction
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

def feed (a w : ℝ) (U : 𝑲 → 𝑲 → 𝑲 → E) : Skein.Input L 𝑿₀ E :=
  fun x i => (((4*a:ℝ):ℂ)⁻¹) • Dahlia.bundle w U x i

theorem dot (hw : 0 < w) (he : K = k+u+v) :
    ∑ i, (𝑨 k u v i : ℂ) • Fennel.pack w T K i = 𝑻 k u v := by
  rw [Fintype.sum_prod_type (α₁:=𝑲),sum_comm,Fennel.pass]
  refine sum_congr rfl fun m _ => ?_
  rw [smul_sum]
  refine sum_congr rfl fun z _ => ?_
  have hp : (√(Dahlia.density w z):ℂ) ≠ 0 := by
    exact_mod_cast (sqrt_pos.mpr (Dahlia.density_pos hw z)).ne'
  simp only [packet,Fennel.pack,he,Fennel.prune]
  split
  · rw [smul_smul,smul_smul]
    congr 1
    push_cast
    simp only [div_eq_mul_inv]
    field_simp
  rw [Complex.ofReal_zero,zero_smul,smul_zero,smul_zero]

theorem combine (hw : 0 < w) (x : Index L) :
    ∑ i, table σ 𝑨 x i • Fennel.pack w T x.1 i =
      Skein.bulk (PairLog.coefficient σ 𝑻) x := by
  simp only [table,Complex.ofReal_mul,Complex.ofReal_add,←smul_smul,add_smul,
    sum_add_distrib,←smul_sum]
  have hh : x.1 = Skein.last x + Tray.kp x + Tray.kq x := by
    unfold Skein.last Tray.kp Tray.kq;abel
  rw [dot hw hh,dot hw (show x.1 = Tray.kp x + Tray.kq x + Skein.last x by unfold Skein.last Tray.kp Tray.kq;abel),
    dot hw (show x.1 = Tray.kq x + Skein.last x + Tray.kp x by unfold Skein.last Tray.kp Tray.kq;abel)]
  simp only [Skein.bulk,PairLog.coefficient,PairLog.triple,Skein.last,Tray.kp,Tray.kq,
    Complex.ofReal_mul,←smul_smul]

theorem build {U : 𝑲 → 𝑲 → 𝑲 → E} (hw : 0 < w)
    (h : T = fun z K m => fourier (fun x₀ => U z x₀ m) K) :
    Skein.build (table σ 𝑨) (feed a w U) =
      Skein.bulk (PairLog.coefficient σ (𝑮 • 𝑻)) := by
  funext x
  have hg (i : 𝑿₀) :
      fourier (fun y => feed a w U y i) x.1 = 𝑮 • Fennel.pack w T x.1 i := by
    rcases i with ⟨z,m⟩
    rw [h,Fennel.pack]
    simp only [feed,Dahlia.bundle,fourier,smul_sum,smul_comm (conj _)]
  rw [Skein.build]
  simp_rw [hg,smul_comm (table σ 𝑨 x _ ) 𝑮,←smul_sum]
  rw [combine hw]
  simp only [Skein.bulk,PairLog.coefficient,PairLog.triple,Pi.smul_apply,smul_add,
    smul_comm 𝑮]

end Hawthorn
end Moat
