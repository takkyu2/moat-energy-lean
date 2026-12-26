module

public import Moat.OnyxSeed
public import Moat.AvensResult

/-! # Private copies of the unfiltered low-frequency state
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Basil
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
local notation "𝑲" => (y^(10:ℤ))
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
local notation "𝑯" => (2*𝛂)
local notation "𝑾" => (2*(𝒃*𝒘))
local notation "𝑷" => ((3*𝒆)^2)
local notation "𝑭₂" => Furrow.direct L N 𝒛 𝒓 𝑷 𝑳
local notation "𝑵" => Vane.normLow 𝑯 𝒘
local notation "𝑴" => Vane.normHigh 8 𝑯 𝒘 𝑾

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

theorem apart (u v : Site L) : Valve.Apart (𝑷₀ u) (𝑸₀ v) :=
  fun _ _ => Mirror.separate (by decide : (0:Fin 9) ≠ 1) _ _ _

theorem matched (u : Site L) : Mimosa.Match (𝑷₀ u) (𝑸₀ u) (𝒗₀ u) := by
  have h : Escort.Clear (1:Fin 9) 6 7 8 := ⟨by decide,by decide,by decide⟩
  have hh : Onyx.commutes 𝒓 (1:Fin 9) (Laurel.seed s θ p n) := by
    intro v f w
    exact Olive.down (d:=𝒓) (β:=𝜷₀) (b:=𝒃₁) (W:=𝑾₁) (f:=𝒇₀) (g:=𝒈) (U:=𝑼)
      (ha:=s.private_mass.pos) (f₀:=𝒇₀) (hc:=s.level.pos)
      h (by decide : (1:Fin 9) ≠ 3) v f w
  intro k
  simp only [Receiver.port,Onyx.quiet (s:=s) (θ:=θ) (p:=p) (n:=n) _ _ _,
    hh _ _ _,Mirror.private_lower s.stretch]

theorem moved (c : Choice s θ p) (hl : -log x ≤ y^2) (u : Site L) :
    Olive.slack (𝑷₀ u) s.density.pos (𝒗₀ u) ≤ Olive.slack (𝑷₀ u) s.density.pos 𝑹₀ := by
  have hn (v : 𝓦) : ‖𝑺 u v‖^2 ≤ ‖v‖^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (Onyx.contract c hl u v) 2
  have hd (i : Bool × Axial.Label L) (v : 𝓦) :
      lower (𝑷₀ u i) (𝑺 u v) = 𝑺 u (lower (𝑷₀ u i) v) := Onyx.quiet u _ _
  have hu (i : Bool × Axial.Label L) (v : 𝓦) :
      raise (𝑷₀ u i) (𝑺 u v) = 𝑺 u (raise (𝑷₀ u i) v) :=
    Olive.up (d:=𝒓) (β:=𝜷₀) (b:=𝒃₁) (W:=𝑾₁) (f:=𝒇₀) (g:=𝒈) (U:=𝑼)
      (ha:=s.private_mass.pos) (f₀:=𝒇₀) (hc:=s.level.pos)
      Birch.left (by decide : (0:Fin 9) ≠ 3) u _ _
  rw [Olive.slack,Olive.slack,Olive.commute hd hu,Valve.charge,Valve.charge]
  refine add_le_add (mul_le_mul_of_nonneg_left (hn _) s.density.pos.le) ?_
  simpa only [one_mul] using Olive.pull
    (fun v => (hn v).trans_eq (one_mul _).symm) hd (Sorrel.offset (𝑷₀ u) s.density.pos 𝑹₀)

theorem branches :
    ∃ w : Site L → 𝓦, ∀ u o, LocalTest.occ (Mimosa.branch (𝑷₀ u) o) (w u) =
      Laurel.primary s θ p n o u 𝑹₀ := by
  unfold Laurel.primary
  rw [Alder.primary Birch.left,Aegis.front,Birch.left.left]
  exact ⟨fun u => 𝔸 u (Aegis.base 𝒇 𝒓 𝒕₁ (0:Fin 9) 1 2 3 4 5 𝑪 𝖊 𝒬 𝒇₀ 𝒮
    s.density.pos s.level.pos u 𝑹₀),fun _ _ => rfl⟩

end Basil
end Moat
