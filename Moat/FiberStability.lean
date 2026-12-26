module

public import Moat.Fiber

/-! # Uniform profile comparison, including the shift in the low radial test
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Fiber
open MeasureTheory Moat.Contour Moat.Atlas
variable {L : ℕ} [NeZero L] {i j : ZMod L} {k q : Site L} {e : Arc}
    {α δ ε η A B C d ρ w a b c r t x y z u v : ℝ}

def amount (o : Bool) (a b x y : ℝ) :=
  if o then (1-b*resp (4*π*x) y)^2/(4*π*a) else resp (4*π*a) b ^ 2

theorem diag (o : Bool) (ha : 0 < a) (b : ℝ) :
    amount o a b a b = part o (4*π*a) b := by
  simp only [amount,part,radial_eq (by positivity : 0 < 4*π*a)]

abbrev Delta := ℝ × ℝ × ℝ × ℝ × ℝ

def lhs (o : Bool) (d : Delta) (p : ℝ × ℝ) :=
  (p.1+d.2.2.1)*amount o p.1 p.2 (p.1+d.1) (p.2+d.2.1)

def rhs (o : Bool) (η : ℝ) (d : Delta) (p : ℝ × ℝ) :=
  (p.1+d.2.2.2.1)*major o η (4*π*(p.1+d.2.2.1)) (p.2+d.2.2.2.2)

theorem local_compare (o : Bool) (ha : 0 < a) (b : ℝ) (hη : 0 < η) :
    ∀ᶠ z : Delta × (ℝ × ℝ) in 𝓝 (0,(a,b)), lhs o z.1 z.2 < rhs o η z.1 z.2 := by
  have hl : ContinuousAt (fun z : Delta × (ℝ × ℝ) => lhs o z.1 z.2) (0,(a,b)) := by
    cases o <;> simp only [lhs,amount,Bool.false_eq_true,↓reduceIte,resp] <;>
      fun_prop (disch := simp only [Prod.fst_zero,Prod.snd_zero,add_zero]; positivity)
  have hr : ContinuousAt (fun z : Delta × (ℝ × ℝ) => rhs o η z.1 z.2) (0,(a,b)) := by
    cases o <;> simp only [rhs,major,part,Bool.false_eq_true,↓reduceIte,resp,radial] <;>
      fun_prop (disch := simp only [Prod.fst_zero,Prod.snd_zero,add_zero]; positivity)
  apply hl.eventually_lt hr
  simp only [lhs,rhs,Prod.fst_zero,Prod.snd_zero,add_zero,diag o ha,major]
  exact mul_lt_mul_of_pos_left (lt_add_of_pos_right _ (by positivity)) ha

def Stable (o : Bool) (α B η ρ : ℝ) := ∀ {a b x y u v z : ℝ},
  α ≤ a → a ≤ 1 → |b| ≤ B →
  |x-a| ≤ ρ → |y-b| ≤ ρ → |u-a| ≤ ρ → |v-a| ≤ ρ → |z-b| ≤ ρ →
  u * amount o a b x y ≤ v * major o η (4*π*u) z

theorem stable (o : Bool) (hα : 0 < α) (B : ℝ) (hη : 0 < η) :
    ∃ ρ : ℝ, 0 < ρ ∧ Stable o α B η ρ := by
  let K := Set.Icc α 1 ×ˢ Set.Icc (-B) B
  have hc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hu : ∀ᶠ d : Delta in 𝓝 0, ∀ p ∈ K, lhs o d p < rhs o η d p :=
    hc.eventually_forall_of_forall_eventually fun ⟨a,b⟩ hp =>
      local_compare o (hα.trans_le hp.1.1) b hη
  obtain ⟨ρ,hρ,he⟩ := Metric.mem_nhds_iff.mp hu
  refine ⟨ρ/2,by positivity,?_⟩
  intro a b x y u v z ha ha' hb hx hy hu hv hz
  have hd : (x-a,y-b,u-a,v-a,z-b) ∈ Metric.ball (0:Delta) ρ := by
    simp only [Metric.mem_ball,Prod.dist_eq,Prod.fst_zero,Prod.snd_zero,
      Real.dist_eq,sub_zero,max_lt_iff]
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
  have hi := he hd (a,b) ⟨⟨ha,ha'⟩,abs_le.mp hb⟩
  simpa only [lhs,rhs,add_sub_cancel] using hi.le

end Fiber
end Moat
