module

public import Moat.BeaconGram

/-! # Guarded return of the extended tip
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Beacon
open Moat.Chords Moat.Shear Moat.Spectral Moat.Ascent Moat.Pane
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}

open Moat.Cloud Moat.Axial Moat.Receiver Moat.Mirror
variable {x z H δ w m β u c b : ℝ} {N : ℕ} {ψ : Wave (Site L)} {Z : Finset (Site L)}
    {Q : Bool → J → Site L → ℝ} {e : Bool → Site L → ℝ}
    {θ : ℝ} {I : Type} [Fintype I] [Nonempty I] {i₀ i₁ i₂ i₃ : I}
open Moat.Dual Moat.LocalTest
variable {y : Site L} {o : Bool} {K : Type} [Fintype K]
    {V : Site L → Bool × K → Op I (Site L)} {P : Bool → K → Site L → ℝ}
    {E : Type} [Fintype E] {F : Bool × K → Site L → ℝ}
    {g : Site L → ℝ} {a s : ℝ}
theorem take_axis {X : Type} [NormedAddCommGroup X] (u : Bool × K → X) (o : Bool) :
    (∑ i, ‖u (o,i)‖^2) ≤ ∑ i, ‖u i‖^2 := by
  rw [Fintype.sum_prod_type]
  exact single_le_sum (f:=fun b => ∑ k, ‖u (b,k)‖^2)
    (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _)) (mem_univ o)

omit [Nonempty I] in
theorem give_idle (h : ∀ y j, idle d (V y j)) (i : I) (P : Bool → K → Site L → ℝ)
    (o : Bool) (y : Site L) : idle d (Sill.give d i P V o y) :=
  idle_sum _ fun j => (port_hidden d i (P o) y j).raise.comp (h y (o,j))

theorem guard (hd : 1 < d) (ha : 0 < a) (hβ : 0 < β) (hb : 0 ≤ b)
    (i : I) (hP : RowBound (packets (P o) y) b)
    {R : E → Space I (Site L) → ℂ}
    (hR : Guard.Included (scaled β (port d i (P o) y)) R)
    (G : Bool × K → Space I (Site L) → ℂ) (v : Wave (Space I (Site L))) :
    ‖∑ j, raise (port d i (P o) y j) (arm G R ha (o,j) v)‖^2 ≤
      (Mirror.fee I d*b/a + 1/β^2)*‖v‖^2 := by
  rw [add_mul,div_eq_mul_one_div (Mirror.fee I d*b),mul_assoc (Mirror.fee I d*b)]
  refine (create_le (port_rows hd i hP) (fun j => arm G R ha (o,j) v)).trans ?_
  refine add_le_add (mul_le_mul_of_nonneg_left ((take_axis (fun k => arm G R ha k v) o).trans
    (Receiver.limited G R ha v)) (mul_nonneg (Mirror.fee_pos I hd).le hb)) ?_
  refine le_trans ?_ (protected_sum ha hβ hR G v)
  rw [Fintype.sum_prod_type]
  exact single_le_sum (f:=fun b => ∑ k, localMass (port d i (P o) y) (arm G R ha (b,k) v))
    (fun _ _ => sum_nonneg (fun _ _ => mass_nonneg ..)) (mem_univ o)

def supplement (d x z : ℝ) (i j l n : I) (Z : Finset (Site L)) (θ t u β : ℝ)
    (Q : Bool → J → Site L → ℝ) (g : Site L → ℝ) (hx : 0 < x^4) (hm : 0 < m) :=
  Sill.give d j (extension Z θ t u)
    (bank d x z i j l n (clip Z θ t) (parts Z (scarf θ t u β)) Q g hx hm)

theorem safe (hd : 1 < d) (hx : 0 < x^4) (hm : 0 < m)
    (hf : Mirror.fee I d*(area g/volume L) ≤ m)
    (hβ : 0 < β) (h : Frame r Z) (hu : 0 < u) (hu' : u ≤ 1/100) (hur : u ≤ 14*r)
    (ht : t ≤ u) (hl : 1 ≤ u*L)
    (i j l n : I) (θ z : ℝ) (Q : Bool → J → Site L → ℝ) :
    let R := supplement d x z i j l n Z θ t u β Q g hx hm
    (∀ o y, idle d (R o y)) ∧
    ∀ o y v, ‖R o y v‖^2 ≤ (Mirror.fee I d * (rowCost*(r*u))/x^4 + 1/β^2)*‖v‖^2 := by
  have hr := h.1
  have hp := rowCost_pos
  have he := Mirror.fee_pos I hd
  refine ⟨give_idle (V:=bank d x z i j l n (clip Z θ t) (parts Z (scarf θ t u β))
    Q g hx hm) (idle_row (i:=i) (o:=j) (j:=l) (s:=x*z) (p:=clip Z θ t)
      (e:=parts Z (scarf θ t u β)) (Q:=bothAxes Q) (ha:=hx)
      (U:=start d n g hm) (idle_start d n g hm)) j _,?_⟩
  intro o y v
  simp only [supplement,Sill.give,LinearMap.sum_apply,LinearMap.comp_apply]
  have hw := guard hd hx hβ (by positivity : 0 ≤ rowCost*(r*u)) j (rows h hu hu' hur ht hl θ o y)
    (protection d β (x*z) θ t u Z j l Q y o) (port d i (clip Z θ t) y) (start d n g hm y v)
  refine hw.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  simpa only [one_mul] using Receiver.seed_bound hd n hm hf y v

end Beacon
end Moat
