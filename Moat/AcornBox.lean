module

public import Moat.AcornWall
public import Moat.AcornMonotone

/-! # Canonical finite-box exclusion without occupancy cutoffs
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Acorn
open Moat.Ruler Moat.Clove
open Moat.Quill Moat.Chords Moat.Spectral Moat.Cloud Moat.Pane Moat.Aperture
variable {L N : ℕ} {x y θ p : ℝ}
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
local notation "𝑷₂" => ((3*𝒆)^2)
local notation "𝑭₂" => Furrow.direct L N 𝒛 𝒓 𝑷₂ 𝑳
local notation "𝑵" => Vane.normLow 𝑯 𝒘
local notation "𝑴" => Vane.normHigh 8 𝑯 𝒘 𝑾
local notation "𝚻" => Quill.tails a 𝒓 𝒉 𝒏 (Quill.directCost 𝒛)
    (Quill.returnCost 𝒛 𝒓) (𝑭/2)
local notation "𝒆₁" => Quill.extra a 𝒓 𝒉 (Quill.returnCost 𝒛 𝒓)
local notation "𝒇₁" => ((102*𝒇*L)^2)
local notation "𝑲₀" => (𝑰₁/2+buffer a/y^2)
local notation "𝒦" => (𝑲₀/𝒘)
variable [NeZero L] {ψ : Wave (Site L)} {s : Base L x y}
local notation "𝑽₀" => ((1+10*𝒆)/2*𝑽)
local notation "𝑪" => Truncated.cost a ψ
variable {K M₁ P₀ : ℝ} {n : ℕ}
local notation "𝑭₀" => (√(K*𝑽₀+𝒆/𝒘*𝑽 + 𝒓^2*M₁)*√𝑪)
local notation "𝔙" => Laurel.rear s θ p n
local notation "𝔓" => channel a 𝒓 𝒛 (pieces L 𝒗) (pieces L (𝒔/16)) 𝒁 𝔙 ψ
local notation "𝜀" => (32*𝒆+y^(-4:ℤ))

variable {q ξ τ ε d t : ℝ}
local notation "𝓒" => Clove.price 𝒛 a 𝛈 ξ 𝒓
local notation "𝓐" => Wren.accurate (s:=s) (θ:=θ) (p:=p) (n:=n) (ψ:=ψ)
  (τ:=t) (C:=1/q^6) (ε:=ε)
set_option maxHeartbeats 1900000

local notation "𝑷₀" => (Lilac.price a ξ y/𝒘)

local notation "𝓑" => ((Lupin.limit + ξ)*(𝒘/𝒏*𝑽))

open Moat.Dilute Moat.Truncated
variable {u : Repulsion} {K' : ℝ}
local notation "𝑷" => Truncated.parameter u
local notation "𝓳" => Jade.bound K x y
local notation "𝓳₁" => Jade.bound K' x y
local notation "𝓛" => (𝜀 < 1/2 ∧ amount a ξ y*(1/𝑰₁+K/y^2) < (1/2-𝜀)^2)

theorem boxes (s : Base L x y)
    (hL : 4 ∣ L) (hx : Drift.Small x) (hl : -log x ≤ y^2)
    (ha : 0 ≤ a) (hq : 0 < q) (hq' : q ≤ 1/2) (hy : spans y q)
    (ht : 0 < τ) (hd₁ : 0 < d) (he : 0 ≤ ε) (he' : ε ≤ q^6)
    (hr : Lupin.rate τ q ≤ ξ)
    (hs : Lupin.side τ q d ε x (y^(-10:ℤ)*log (1/𝒘)) ≤ Lupin.limit + ξ)
    (hy' : ample a y) (hξ : 0 < ξ) (hξ' : spans y ξ)
    (hclock : log (1/𝒘) ≤ y^2/2+ξ)
    (hcut : 𝓛) (hN : N ≤ L^2) (hu : 𝑷 ≤ a) (hk : K ≤ K')
    (hc : 𝑰₁/2 ≤ Jade.ceiling K' y) (hu' : 1+9*𝑷 ≤ 𝑰₁/2*y)
    (hh : Wren.resolved u N K' t (1/q^6) ε s) :
    𝓳 ≤ box u L N := by
  obtain ⟨n,hn,θ,p,c,pg,pw,_,h⟩ := hh
  obtain ⟨ψ,hψ,hg⟩ := exists_ground u L N (fun _ => hN)
  rw [box_val,hg,le_div_iff₀ (volume_pos L)]
  by_contra! hcheap
  have hd := hcheap.le.trans (mul_le_mul_of_nonneg_right
    (threshold s.xpos s.pos hk) (volume_pos L).le)
  obtain ⟨M,_,φ,hφ,hm,h₀,_,h₁⟩ := h ψ hψ hd
  have hE := (Jade.protect s hc hu' (h₀.trans hd)).1
  have h₂ := wall c hn pg pw hL hx hl ha hq hq' hy ht hd₁ he he' hr hs h₁
    hy' hξ hξ' hclock hm hφ hE hcut
  exact hcheap.not_ge (h₂.le.trans ((monotone hu φ).trans h₀))

end Acorn
end Moat
