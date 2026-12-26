module

public import Moat.BeaconUniform
public import Moat.SillSignal

/-! # The commutator cost of the annular tip extension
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
def extension (Z : Finset (Site L)) (θ t u : ℝ) (o : Bool) :=
  Axial.list Z (fun k => cap θ u o k - cap θ t o k)

theorem extend_clip (Z : Finset (Site L)) (θ t u : ℝ) :
    groups (clip Z θ t) + extension Z θ t u = groups (clip Z θ u) := by
  funext o i k
  simp only [groups,extension,Axial.cap,clip,Axial.list,Pi.add_apply]
  ring

def rowCost : ℝ := 1024^2*Axial.cost^2*(48*14)

theorem rowCost_pos : 0 < rowCost := by unfold rowCost Axial.cost; positivity

theorem port_rows (hd : 1 < d) (i : I) (h : RowBound (packets (P o) y) a) :
    RowBound (port d i (P o) y) (Mirror.fee I d*a) := by
  intro j
  simp only [port,private_gram hd,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Mirror.fee_pos I hd),←mul_sum]
  exact mul_le_mul_of_nonneg_left (h j) (Mirror.fee_pos I hd).le

theorem rows (h : Frame r Z) (hu : 0 < u) (hu' : u ≤ 1/100) (hur : u ≤ 14*r)
    (ht : t ≤ u) (hl : 1 ≤ u*L) (θ : ℝ) (o : Bool) (y : Site L) :
    RowBound (packets (extension Z θ t u o) y) (rowCost * (r*u)) := by
  have hp := double_cost h h.1 le_rfl le_rfl
  let X := 1024*Axial.scale Z*Axial.scale Z
  have hx : 0 < X := hp.amplitude
  have he (j : Label L) (k : Site L) :
      |extension Z θ t u o j k| ≤ |pair Z j k| := by
    rw [extension,Axial.list,abs_mul]
    have hu₁ := cap_unit θ u o k
    have ht₁ := cap_unit θ t o k
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr (by constructor <;> linarith))
  apply packet_rows
  intro i
  obtain ⟨w,hw⟩ := hp.localize i
  refine (bounded_sum _ (S:=Aperture.window w (14*r) u)
    (a:=1024^2*Axial.cost^2) ?_ ?_).trans ?_
  · intro k hk
    by_cases hm : k ∈ shell L u
    · have hn : pair Z i k = 0 := not_ne_iff.mp fun e => hk (mem_filter.mpr ⟨hm,hw k e⟩)
      simp [extension,Axial.list,hn]
    have hn : k ∉ shell L t := fun e => hm (mem_shell.mpr ((mem_shell.mp e).trans ht))
    simp [extension,Axial.list,Axial.cap,cut,hm,hn]
  · intro k
    have hj : ∀ j, |pair Z j k| ≤ X := fun j => (hp.regular j).size k trivial
    refine (mul_le_mul ((he i k).trans (hj i)) ((sum_le_sum fun j _ => he j k).trans
      ((hp.thin k).linear hx.le hj)) (sum_nonneg fun _ _ => abs_nonneg _) hx.le).trans ?_
    exact (le_of_eq (by ring : X*(Axial.load Z^2*X) = Axial.load Z^2*X^2)).trans hp.cost
  · refine (mul_le_mul_of_nonneg_left (Aperture.window_count w hu hu' hur hl)
      (by positivity : 0 ≤ 1024^2*Axial.cost^2)).trans_eq ?_
    unfold rowCost
    ring

omit [Nonempty I] [Fintype K] in
theorem port_smul (d β : ℝ) (i : I) (P : K → Site L → ℝ) (y : Site L) :
    scaled β (port d i P y) = port d i (fun k q => β*P k q) y := by
  have hh (k : K) (z : Site L) :
      packet (fun q => β*P k q) y z = (β:ℂ)*packet (P k) y z := by
    simp only [packet,Complex.ofReal_mul,mul_sum,mul_assoc]
  funext k x
  simp only [scaled,Guard.scale,port,privateMode,Color.paint,hh]
  split_ifs <;> ring

omit [Nonempty I] in
theorem protection (d β s θ t u : ℝ) (Z : Finset (Site L)) (i j : I)
    (Q : Bool → J → Site L → ℝ) (y : Site L) (o : Bool) :
    Guard.Included (scaled β (port d i (extension Z θ t u o) y))
      (extra d i j s (parts Z (scarf θ t u β)) (bothAxes Q) y) := by
  rw [port_smul]
  have he : (fun k q => β*extension Z θ t u o k q) = groups (parts Z (scarf θ t u β)) o := by
    funext k q
    simp only [groups,parts,extension,Axial.list,scarf,mul_assoc]
  rw [he]
  intro v
  refine le_trans ?_ (Guard.left _ _ v)
  conv_rhs => rw [localMass,Fintype.sum_prod_type]
  exact single_le_sum (f:=fun b => ∑ k, ‖lower (port d i (parts Z (scarf θ t u β)) y (b,k)) v‖^2)
    (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _)) (mem_univ o)

end Beacon
end Moat
