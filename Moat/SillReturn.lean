module

public import Moat.SillSend
public import Moat.SillTake

/-! # Returning the axial leg from the three annihilations
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Sill
open Moat.Chords Moat.Shear Moat.Spectral Moat.Plateau
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}
variable {Z Y W : Finset (Site L)} {s ε b : ℝ} {n : ℕ}
variable {o : Bool} {i j : Site L} {w a u R H : ℝ}
local notation "𝒴" => Aperture.disk L r
local notation "𝒲" => Aperture.disk L (r+16*s)
variable {m f h g₀ μ : Site L → ℝ} {U : Bool → Site L → ℝ}
open Moat.Mirror Moat.Record Moat.Dual Moat.Receiver
variable {I K : Type} [Fintype I] [Fintype K] [Nonempty I]
    {V : Site L → Bool × K → Op I (Site L)}
    {p₀ : Bool × K → Site L → ℝ} {v : Bool → K → Site L → ℝ}
    {ψ : Wave (Site L)}

def give (a : ℝ) (i : I) (v : Bool → K → Site L → ℝ)
    (V : Site L → Bool × K → Op I (Site L)) (o : Bool) : Mirror.Test I L :=
  fun y => ∑ b, raise (port a i (v o) y b) ∘ₗ V y (o,b)

omit [Nonempty I] in
theorem prime_eq {E : Type} [Fintype E] {x z g : ℝ}
    (i e j l : I) (p₀ : Bool × K → Site L → ℝ) (q : E → Site L → ℝ)
    (F : Bool → J → Site L → ℝ) (f : Site L → ℝ) (hx : 0 < x^4) (hg : 0 < g) :
    prime a x z i e j l p₀ q F f hx hg =
      give a i (groups p₀) (bank a x z i e j l p₀ q F f hx hg) := by
  funext o y
  apply LinearMap.ext
  intro φ
  simp only [prime,view,give,bank,row,arm,seat,groups,port,
    LinearMap.sum_apply,LinearMap.comp_apply,LocalTest.occ_apply]

theorem return_one (ha : 1 < a) (i : I) (ψ : Wave (Site L)) (o : Bool)
    (v : Bool → K → Site L → ℝ) (V : Site L → Bool × K → Op I (Site L))
    (p q : Site L → ℝ) :
    P ψ (tag a (give a i v V o)) p q =
      ∑ b, ∑ y, (⟪V y (o,b) (record I a ψ),record I a
        (lower (packet p y) (lower (packet q y) (lower (packet (v o b) y) ψ)))⟫_ℂ).re := by
  rw [P,packet_pair ha i,sum_comm]
  simp only [give,LinearMap.sum_apply,LinearMap.comp_apply,sum_inner,Complex.re_sum,
    raise_adj,port,private_lower ha]
  refine sum_congr rfl fun y _ => sum_congr rfl fun b _ => ?_
  rw [lower_comm (packet (v o b) y) (packet q y),
    lower_comm (packet (v o b) y) (packet p y),lower_comm (packet q y) (packet p y)]

theorem return_line (ha : 1 < a) (i : I) (ψ : Wave (Site L))
    (v : Bool → K → Site L → ℝ) (V : Site L → Bool × K → Op I (Site L))
    (F w : Bool → J → Site L → ℝ) :
    Receiver.line a F V v w ψ =
      ∑ o, ∑ j, P ψ (tag a (give a i v V o)) (F o j) (w o j) := by
  simp_rw [return_one ha]
  exact sum_congr rfl fun _ _ => sum_comm

end Sill
end Moat
