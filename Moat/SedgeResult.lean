module

public import Moat.SedgeBound
public import Moat.SedgeCompare

/-! # Protected four-particle input and quantitative response of its moved leg
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Sedge
open Moat.Ruler
open Moat.Quill Moat.Chords Moat.Spectral Moat.Cloud Moat.Pane Moat.Aperture
open Moat.Receiver Moat.Escort Moat.Mirror
variable {L N : ℕ} [NeZero L] {x y : ℝ}
variable {s : Base L x y} {θ p : ℝ} {n : ℕ}
local notation "𝒛" => sizes L x y θ p
local notation "𝒔" => (x^800*y^(1000000000:ℤ))
local notation "𝒗" => (p+16*𝒔)
local notation "𝑽" => volume L
local notation "𝒁" => pieces L 𝒔
local notation "𝒆" => (y^(-8:ℤ))
local notation "𝒘" => (x^800/y)
local notation "𝛂" => (y^(-100000:ℤ))
local notation "𝒅" => (x^400*y^(-1000:ℤ))
local notation "𝛔" => (x^800*y^(-2000000000:ℤ))
local notation "𝒖" => (x^800*y^(-2500000000:ℤ))
local notation "𝒃" => (y^(10000000:ℤ))
local notation "𝒕" => (x^1200*y^(400:ℤ))
local notation "𝜈" => (2*x^800)
local notation "𝒎" => (2*x^1200)
local notation "𝒏" => x^1600
set_option exponentiation.threshold 6000

local notation "𝑱" => ⌈y^4⌉₊
local notation "𝒂" => (𝒃*𝒘/4)
local notation "𝝉" => (16*𝒖)
local notation "𝑨" => (x^400*y^(200:ℤ))
local notation "𝑹" => (𝒏*𝑽)
set_option maxHeartbeats 600000
local notation "𝒓" => (1+𝒆)
local notation "𝒄" => (𝒏*y^(-20:ℤ))
local notation "𝒂₀" => (𝒏*y^(-32:ℤ))
local notation "𝒃₁" => (y^(-100:ℤ))
local notation "𝜷" => (y^(20:ℤ))
local notation "𝜷₀" => (y^(24:ℤ))
local notation "𝑩" => (y^(100:ℤ))
local notation "𝒘₁" => (x^800*y^(-3000:ℤ))
local notation "𝑫" => (y^(-10000:ℤ)/x^400)
local notation "𝑮" => (y^(200:ℤ))
local notation "𝑰" => Fin 9
local notation "𝑭" => Mirror.fee 𝑰 𝒓
local notation "𝒕₁" => (y^(-300000:ℤ))
local notation "𝛅" => (x^1601+x^4000/𝒕^2)
local notation "𝒇" => (64/(𝒖*L))
local notation "𝒉" => (y^(-50000000000:ℤ))
local notation "𝒃₀" => (𝒘*y^(10:ℤ))
variable {a : ℝ}
local notation "𝛈" => (y^(-50000000:ℤ))
local notation "𝑰₁" => Contour.phaseI
local notation "𝑳" => (Mica.leading 𝛈/𝒘)
local notation "𝒀" => (𝒓^3*(Mica.price a 𝒘 𝛈*𝒘))
local notation "𝒳" => Cloud.part L 𝒖
local notation "𝒴" => Aperture.disk L p
local notation "𝒲" => Aperture.disk L 𝒗
local notation "𝒁₁" => pieces L (10*𝒗)
local notation "𝒗₁" => pieces L 𝒗
local notation "𝑾₁" => pieces L (8*(10*𝒗))
local notation "𝛘" => Roving.pad 𝒁₁ 𝑾₁ (10*𝒗)
local notation "𝒇₀" => Axial.core (L:=L) θ 𝒕
local notation "𝒈" => (Cedar.sleeve L θ 𝒖 𝛔 - 𝒇₀)
local notation "𝑼" => Bower.list 𝒳 8 𝒁 𝒴 𝒲 θ (3*𝛂) 𝒔 𝒘₁ n
local notation "𝑭₀" => Vane.far 𝒳 8 (3*𝛂) (𝒃*𝒘/2)
local notation "𝓏" => Sap.capSize 𝒛 𝒕
local notation "𝑪" => Axial.clip 𝒗₁ θ 𝒕
local notation "𝖊" => Furrow.shield 𝒗₁ 𝓏 𝜷
local notation "𝜇" => Tray.distribution 𝒳 8
local notation "𝑸" => Vane.high 𝒳 8 (2*𝛂) 𝒃 𝒘 𝒴 𝒲 𝜇 𝑭₀
local notation "𝒬" => Roving.grid 𝒁₁ 𝑸
local notation "𝒮" => edges L (16*(x^404)^2) (x^1198)
local notation "𝚽" => Aegis.rear 𝒇 𝒓 𝒕₁ (0:Fin 9) 1 2 3 4 5 𝑪 𝖊 𝒬 𝒇₀ 𝒮
    s.density.pos s.level.pos
local notation "𝔸" => Escort.send 𝒓 𝜷₀ 𝒃₁ (6:Fin 9) 7 8 𝑾₁ 𝒇₀ 𝒈 𝑼 s.private_mass.pos 6 𝒇₀
local notation "𝔹" => Escort.send 𝒓 𝜷₀ 𝒃₁ (6:Fin 9) 7 8 𝑾₁ 𝒇₀ 𝒈 𝑼 s.private_mass.pos 7 𝒈


variable {ψ : Wave (Site L)}
local notation "𝑺" => Laurel.seed s θ p n
local notation "𝑷₀" => Receiver.port 𝒓 (0:Fin 9) 𝑪
local notation "𝑸₀" => Receiver.port 𝒓 (1:Fin 9) 𝑪
local notation "𝑹₀" => Mirror.record 𝑰 𝒓 ψ
local notation "𝒗₀" => (fun u => 𝑺 u 𝑹₀)
local notation "𝓦" => Wave (Space 𝑰 (Site L))
set_option maxHeartbeats 1800000

open Moat.LocalTest Moat.Mimosa Moat.Guard
variable {W S : Finset (Site L)} {w d : ℝ} {o : Bool} {g : Space (Fin 9) (Site L) → ℂ}
local notation "𝑲" => Site L
local notation "𝑱₀" => Axial.Label L
local notation "𝒯" => Basil.cells s θ p n W o
local notation "𝒞" => 𝒯 𝑹₀
local notation "𝑯" => Aegis.main 𝑰 𝒓 𝒮

variable {B C : Axial.Label L → Site L → ℝ} {b e t : ℝ}
local notation "𝑷₁" => Receiver.port 𝒓 (0:Fin 9)
local notation "𝒬₀" => back 𝑷₀ s.density.pos o 𝒞
local notation "𝕋" => stack 𝑷₀ s.density.pos o 𝒞

local notation "𝑿₀" => Avens.residual
local notation "𝒟" => (∑ u, ∑ m, ‖Basil.rest s θ p o u (𝒞 u m)‖^2)

def column (s : Base L x y) (θ p : ℝ) (n : ℕ) (W : Finset 𝑲) (o : Bool)
    (ψ : Wave 𝑲) (d t : ℝ) :=
  Aspen.protect d t 𝑯
    (stack (Receiver.port 𝒓 (0:Fin 9) (Axial.clip (pieces L (p+16*𝒔)) θ 𝒕)) s.density.pos o
      (Basil.cells s θ p n W o (Mirror.record 𝑰 𝒓 ψ)))

def wave (s : Base L x y) (θ p : ℝ) (n : ℕ) (W : Finset 𝑲) (o : Bool)
    (ψ : Wave 𝑲) (d t : ℝ) (B : 𝑱₀ → 𝑲 → ℝ) :=
  Aspen.protect d t 𝑯
    (back (Receiver.port 𝒓 (0:Fin 9) (Axial.clip (pieces L (p+16*𝒔)) θ 𝒕)) s.density.pos o
      (Basil.cells s θ p n W o (Mirror.record 𝑰 𝒓 ψ)) (𝑷₁ B))

local notation "𝔘" => column s θ p n W o ψ d t
local notation "𝔚" => wave s θ p n W o ψ d t

theorem transfer (A : 𝑱₀ → 𝑲 → ℝ) (f : 𝑲 → ℝ) (z : 𝑲) :
    (fun u m => Linen.returned 𝒓 (0:Fin 9) f A (fun v j => 𝔘 v (m,j)) z u) =
      𝔚 (Linen.take f A z) :=
  returned 𝒓 d t 0 𝒮 f A 𝑷₀ s.density.pos o 𝒞 z

theorem column_bound (c : Choice s θ p) (hl : -log x ≤ y^2)
    (hw : Frame w W) (hψ : State .hard N ψ) (ht : 1 ≤ t) :
    Skein.raw 𝔘 ≤ 𝑽 ∧
    Skein.single d 𝑯 𝔘 + Skein.pair d 𝑯 𝔘 + Verbena.triple d 𝑯 𝔘 ≤ 2*𝑽/t^2 := by
  have hh : Skein.raw 𝕋 ≤ 𝑽 := (stack_le ..).trans (cells_raw c hl hw hψ)
  exact ⟨(Aspen.raw_le ..).trans hh,
    (Aspen.capped_all ht ..).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by norm_num)) (sq_nonneg _))⟩

theorem result (c : Choice s θ p) (pw : Plateau.Window 𝒔 p 𝒆 𝒁)
    (hl : -log x ≤ y^2) (hw : Frame w W) (hψ : State .hard N ψ)
    (q : Particles s N) (he : kinetic ψ ≤ x^4000*𝑽)
    (hd : 0 < d) (hL : 1 ≤ d*L) (hb : b^2 ≤ 1) (B : 𝑱₀ → 𝑲 → ℝ) :
    (∑ u, ∑ m, ‖𝔚 B u m - (b:ℂ) • (√𝒏:ℂ) • 𝒞 u m‖^2) ≤
      2*charge 𝒓 ψ (discrepancy B 𝑪 o b) +
      4*𝒏*(4*t^2*((102*d*L)^2*(x^1601*𝑽)) + 𝒟) := by
  have hh (u m : 𝑲) : ‖𝔚 B u m - (b:ℂ) • (√𝒏:ℂ) • 𝒞 u m‖^2 ≤
      2*‖𝒬₀ (𝑷₁ (discrepancy B 𝑪 o b)) u m‖^2 +
      4*𝒏*(‖(Aspen.protect d t 𝑯 𝒞 - 𝒞) u m‖^2 + ‖Basil.rest s θ p o u (𝒞 u m)‖^2) := by
    unfold back
    rw [port_diff]
    exact compare (𝑷₀ u) s.density.pos o (𝑷₁ B u) hb (Myrtle.scaled t (Aegis.crop d u 𝑯)) (𝒞 u m)
  refine le_trans (sum_le_sum fun u _ => sum_le_sum fun m _ => hh u m) ?_
  simp only [sum_add_distrib,←mul_sum]
  refine add_le_add (mul_le_mul_of_nonneg_left (bound c pw hl hw hψ _) (by norm_num))
    (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by positivity))
  refine (Aspen.distance d t 𝑯 𝒞).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (cells_single c hl hw hd hL).trans (mul_le_mul_of_nonneg_left
    (Facet.depleted hψ s.xpos s.tiny s.sub q.high_count he) (sq_nonneg _))

end Sedge
end Moat
