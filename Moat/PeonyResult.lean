module

public import Moat.PeonyRatio
public import Moat.PeonyPartner
public import Moat.PeonyChart

/-! # The sum of the signed trimer response and the physical four-body score
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Peony




open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ


variable {s : Bool} {x y w z t : ℝ} {e : Arc}
variable {F : Momentum → ℝ}

open Fiber Tiles Atlas Ribbon
variable {L : ℕ} [NeZero L] {K : Site L}
local notation "𝑽" => Moat.volume L
variable {α B ρ : ℝ} {f : Site L → ℝ}
set_option exponentiation.threshold 5000

open Chords
open Shear hiding Arc
open Drift hiding step radial
variable {u : ℝ × ℝ} {q : Momentum} {a b c r m : ℝ}

variable {G : Momentum → ℝ → ℝ} {H : ℝ × ℝ → ℝ} {o : Bool}

variable {j i P : Site L} {D v : Momentum} {U : Momentum × ℝ × ℝ}
variable {W : Site L → Site L → ℝ}

variable {d : Momentum → ℝ}

variable {l k : Site L} {C t₀ δ τ p : ℝ}
local notation "𝑺" => Duet.tip L

open Moat.Offset
local notation "𝑶" => Loam.cut p w
local notation "𝒖" => other P j
local notation "𝑯" => Scale x L (p^6) (1/p) w

local notation "𝑸" => arc e (Prod.fst u)
local notation "𝒁" => 2*Offset.value w P*Offset.value w (other P j)
local notation "𝑨" => Cove.denom w j P
local notation "𝒚" => (D,u)


local notation "𝑫" => Offset.endpoint w d
local notation "𝑭" => Far (p^6) (1/p) w
local notation "𝒅" => d D
local notation "𝒎" => Offset.mix (Z 𝑸 (Prod.snd u)) (Z 𝑸 (moved D 𝑸 (Prod.snd u)))

variable {β : Transfer.Point → ℝ}
local notation "𝑩" => β (Dill.point w j P)
local notation "𝑬" => β (Transfer.atArc e (D,u))
local notation "𝒁₀" => (mix (Offset.value w P) (Offset.value w (other P j)))
local notation "𝑪" => (cost (momentum P))
local notation "𝒞" => (cost 𝑸)
local notation "𝒜" => (a₀ D 𝑸 (Prod.snd u))
local notation "𝑹" => (J 𝑸 / J (Ribbon.point e w u))
set_option maxHeartbeats 800000

theorem clipped (h : Both x L (p^6) (1/p) w e u D P j) (hL : 4 ∣ L)
    (hd : Tame C d) (hb : Dill.Tame C β) (hc : 4*C ≤ 1/x) :
    |sheet e w (grid (L:=L) w d β) (D,u)-chart d β e (D,u)| ≤ x^18 := by
  rw [sheet_value h.offset,h.value,grid,trim,mix_change,chart_eq,mul_assoc,←mul_sub,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (density_bound h.base)).trans
    (Peony.ratio h hL hd hb hc)

theorem matches_grid (hL : 4 ∣ L) (h : 𝑯) (hd : Tame C d) (hb : Dill.Tame C β)
    (hc : 4*C ≤ 1/p) (hp : p^6 ≤ 1/(2*C)) :
    matchesOn x (p^6) (1/p) w (grid (L:=L) w d β) (chart d β) := by
  rintro e ⟨D,u⟩ hz
  by_cases hh : ∃ j P, Both x L (p^6) (1/p) w e u D P j
  · obtain ⟨j,P,hP⟩ := hh
    exact Or.inl ⟨hP.window,clipped hP hL hd hb (hc.trans h.bound)⟩
  refine Or.inr ⟨fun hi => hh (inner_both h e hz hi),?_⟩
  by_contra hn
  obtain ⟨j,P,hj,hP,hN⟩ := sheet_hit h hz
    (fun _ _ hn => (retained h hb hc hp (active hn)).1.1) hn
  obtain ⟨_,ho,hj'⟩ := retained h hb hc hp (active hN)
  exact hh ⟨j,P,⟨hP,hj,hj'⟩,ho.1⟩

theorem price (hb : Dill.Tame C β) (j P : Site L) :
    β (Dill.point w j P)^2/(2*cost (momentum P)) =
      Oat.principal C false P * β (Dill.point w j P)^2/4 := by
  by_cases hj : β (Dill.point w j P) = 0
  · simp [hj]
  have hp := hb.pos
  have hm := (one_div_le_one_div_of_le hp (show C ≤ 2*C by linarith only [hp])).trans
    (remote hb hj false)
  rw [Oat.principal,max_eq_right hm,cost,show J (momentum P) = jac false P from rfl]
  ring

def response (L : ℕ) [NeZero L] (w : ℝ) (d : Momentum → ℝ) (β : Transfer.Point → ℝ) :=
  Offset.avg (L:=L) w (trim w d β)

theorem together (hb : Dill.Tame C β) :
    Offset.avg (L:=L) w (grid w d β) = response L w d β + Lotus.score L C w β/4 := by
  simp only [Offset.avg,grid,price hb,sum_add_distrib,←sum_div,response,Lotus.score]
  ring

theorem result (hL : 4 ∣ L) (h : 𝑯) (hd : Tame C d) (hb : Dill.Tame C β)
    (hf : Profile d) (ha : Transfer.Admissible β)
    (hc : 4*C ≤ 1/p) (hp : p^6 ≤ 1/(2*C)) :
    |response L w d β + Lotus.score L C w β/4 - gain d β| ≤
      Offset.error x (p^6) (1/p) (chart d β) := by
  rw [←together hb,←Peony.integral hf ha]
  exact Offset.compare h (fun _ _ hn => (retained h hb hc hp (active hn)).1.1)
    (matches_grid hL h hd hb hc hp) (test hf ha)

theorem error_zero {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {X P : ι → ℝ} (hx : Tendsto X l (𝓝 0)) (hp : Tendsto P l (𝓝[>] 0))
    (hd : Profile d) (hb : Transfer.Admissible β) :
    Tendsto (fun i => Offset.error (X i) (P i ^6) (1/P i) (chart d β)) l (𝓝 0) := by
  apply Offset.error_zero hx _ _ (test hd hb)
  · simpa using (tendsto_nhds_of_tendsto_nhdsWithin hp).pow 6
  · simpa only [one_div,Function.comp_def] using tendsto_inv_nhdsGT_zero.comp hp

end Peony
end Moat
