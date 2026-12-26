module

public import Moat.LagoonResult
public import Moat.FurrowPaired
public import Moat.VaneWindow
public import Moat.OffsetWidth

/-! # Exact contraction on the interior of a transverse leg
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Wren
open Moat.Chords Moat.Shear Moat.Spectral Moat.EdgeMask Moat.Axial Moat.Aperture
open Moat.Receiver Moat.Flux Moat.Lagoon
variable {L n : ℕ} [NeZero L] {H : Type} [Fintype H]
    {k v P ζ : Site L} {o : Bool}
    {r d a A B C δ θ α ε t w s p u b R : ℝ} {Z Y W X : Finset (Site L)}
    {f g m μ : Site L → ℝ} {U : Bool → Site L → ℝ}
    {F : Bool → Label L → Site L → ℝ} {G Q : Bool → H → Site L → ℝ}
local notation "𝒴" => disk L p
local notation "𝒲" => disk L (p+16*s)
local notation "𝚫" => (2*(n:ℝ)*u)

def sample (F : Bool → Label L → Site L → ℝ) (G : Bool → H → Site L → ℝ)
    (ζ v : Site L) :=
  Receiver.fold (fun _ : Site L => Patchwork.couple F G ζ (-v))

def direct (W : Finset (Site L)) (F : Bool → Label L → Site L → ℝ)
    (G Q : Bool → H → Site L → ℝ) (ζ v : Site L) (o : Bool) :=
  Lagoon.value (collapse (sample F G ζ v) (byAxis (Label L) Q)) W ζ v o

theorem pairing (hw : Pane.Frame r W) (hi : ∀ j, F o j ζ = Axial.pair W j ζ)
    (hv : ∀ j, F o j (-v) = 0) (G Q : Bool → H → Site L → ℝ) :
    direct W F G Q ζ v o = ∑ j, G o j (-v)*Q o j v := by
  simp only [direct,Lagoon.value,collapse,sample,Receiver.fold,byAxis,Patchwork.couple,
    hi,hv,zero_mul,add_zero,mul_assoc,←mul_sum]
  conv_lhs =>
    arg 2; ext j
    rw [←mul_assoc,mul_right_comm,←sq]
  rw [←sum_mul,double_sum hw,one_mul]

theorem angle (hy : Pane.Frame (t/16) Y) (hθ : 0 < θ)
    (hζ : height ζ ≤ t/4) (hj : jac o ζ ≤ θ) (j : Label L) :
    Axial.mask W Y θ t o j ζ = Axial.pair W j ζ := by
  rw [Axial.mask,Axial.list,EdgeMask.expand,tip_core hθ hj,EdgeMask.inner hy hζ,
    one_mul,one_mul]

theorem inactive (hθ : 0 < θ) (hv : 2*θ ≤ jac o v) (j : Label L) :
    Axial.mask W Y θ t o j (-v) = 0 := by
  have hh : 2*θ ≤ jac o (-v) := by rw [Sill.jac_neg];exact hv
  rw [Axial.mask,Axial.list,EdgeMask.expand,tip_off hθ hh,zero_mul,zero_mul]

theorem reflected (hα : 0 < α) (hx : 0 < (X.card:ℝ)) (ht : ∀ x ∈ X, gap x 0 ≤ u)
    (hp : Plateau.Window s p ε Z) (hd : 𝚫 ≤ 4*s)
    (hm : m (-v) = 1) (hf : f v = 1) (μ g : Site L → ℝ) (U : Bool → Site L → ℝ)
    (o : Bool) :
    2*(∑ j, Sill.send α Z 𝒴 m o j (-v) * Vane.receive X n α 𝒴 𝒲 μ g f U o j v) =
    Sill.rest μ g U o v := by
  have he := (Vane.values hp hx ht n).2.1 0 (by rw [gap_zero,zero_add];exact hd)
  simp only [Vane.receive,hf,one_mul,mul_left_comm (Sill.send α Z 𝒴 m o _ (-v))
    (Sill.rest μ g U o v),←mul_sum]
  rw [mul_left_comm 2 (Sill.rest μ g U o v),Vane.cancel hα,neg_add_cancel,he,hm,mul_one,mul_one]

theorem broad (hx : 0 < (X.card:ℝ)) (ht : ∀ x ∈ X, gap x 0 ≤ u)
    (ha : 0 < a) (hj : ∀ o, 2*a+𝚫 ≤ jac o v) :
    Vane.broad X n a (-v) = 1 := by
  refine Tray.level_same hx ht ?_
  intro k hk
  refine remote_core ha fun o => ?_
  linarith only [hj o,hk,gap_comm k (-v),Sill.jac_neg o v,(perturb o k (-v)).1]

end Wren
end Moat
