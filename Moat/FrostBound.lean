module

public import Moat.FrostGain
public import Moat.FrostPrice

/-! # A single explicit error independent of the band angle
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Frost
open Moat.Chords Moat.Spectral Moat.Ladder
variable {L N j n : ℕ} [NeZero L] {I : Type} [Fintype I] {S : Finset (Site L)}
    {ψ : Wave (Site L)} {o : Bool}
    {θ τ r w σ α ν t D ρ a b B h d G K δ u e R y h₀ : ℝ}
local notation "𝑉" => volume L
local notation "𝑃" => (√τ*√t)
local notation "𝑄" => ((w+ν)*D)
local notation "𝑇" => (ν*𝑉)
local notation "𝑭" => (h*𝑇*𝑄)
local notation "𝑹" => (r*√r*(r+ν))

structure Scales (I : Type) [Fintype I] (j : ℕ) (θ r w σ α ν D ρ a b B G K : ℝ) : Prop where
  pos : 0 < ν
  area : ν^2 ≤ r*θ^2
  root : 0 ≤ D
  thin : 1 ≤ r*D^2
  broad : √α ≤ w*D^2
  upper : ρ ≤ 2
  gain : 0 ≤ G
  price : 4*(1/b^2 + Mirror.fee I ρ * (B*128000) * ν^2 / a) ≤ G^2
  steps : √j+1 ≤ K
  cost : requirement σ ≤ K^2

def amount (r w h ν D G K : ℝ) :=
  2560000*h*ν*D + 2*10^170*G*(K*h*((w+ν)*D) + r*√r*(r+ν))

theorem combine {P A C X : ℝ} (hp : 0 < P) (_hv : 0 < ν) (ha : 0 ≤ A)
    (hx : 0 ≤ X) (h₁ : A*ν ≤ G*P) (h₂ : P*C ≤ X*ν) :
    2*A*C ≤ 2*G*X := by
  apply le_of_mul_le_mul_left _ hp
  linarith only [mul_le_mul_of_nonneg_left h₂ ha,mul_le_mul_of_nonneg_right h₁ hx]

variable [Nonempty I]

theorem bound (sc : Scales I j θ r w σ α ν D ρ a b B G K)
    (p : Cedar.Bands L θ r u σ w d e R δ h₀ y h α) (hθ : 8*θ ≤ τ) (hα : τ ≤ α)
    (hψ : State .hard N ψ) (he : kinetic ψ ≤ h^2*N)
    (hn : (N:ℝ) ≤ ν^2*𝑉) (hl : (102*d*L)^2*occ ψ (univ \ S) ≤ 𝑉)
    (hρ : 1 < ρ) (ha : 0 < a) (hb : 0 < b) (hB : 0 ≤ B) (o : Bool) :
    Bower.cost I ρ a b B ψ o N j h r θ w τ σ d S ≤ amount r w h ν D G K*𝑉 := by
  have q := widths p hθ hα sc.pos sc.area sc.root sc.thin sc.broad
  have hu := p.slice hθ hα
  have hs : σ ≤ τ/4 := by linarith only [p.base.bound,p.base.scale,hθ,p.angle]
  have ht := q.radial
  have hτ := hu.tau
  have hk : 0 < K := by linarith only [sc.steps,sqrt_nonneg ↑j]
  have hc := Ladder.count_le (Canopy.state hψ o) p.step
    ((Canopy.energy ψ o).trans_le he) τ
  have hn' := population hn sc.pos
  have h₁ := radial q hn' p.step hc
  have h₂ := price q hn' p.step he p.base.pos hs hu.top hρ sc.upper hk sc.cost hl
    p.angle hu.ratio sc.steps hc
  have h₃ := gain q rfl hρ ha hb hB sc.gain sc.price
  have h₄ := Reed.gain_pos hρ ha hb
    (by positivity : 0 ≤ B*(128000*τ*selected r w τ)) I
  have hr := q.scale
  have hv := q.pos
  have hw := q.right
  have hh := p.step
  have hd := sc.root
  have h₅ := combine (P:=√τ*√(selected r w τ)) (X:=10^170*(K*h*𝑄+𝑹)*𝑉)
    (by positivity) hv h₄.le (by have := volume_pos L;positivity) h₃
    (h₂.trans_eq (by ring))
  rw [Bower.cost,amount]
  exact (add_le_add h₁ h₅).trans_eq (by ring)

end Frost
end Moat
