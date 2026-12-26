module

public import Moat.LensCharges

/-! # Weighted normal cost for the two-annihilation inequality
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Lens
open Moat.Localized Moat.Spectral Moat.Dual
variable {L : ℕ} [NeZero L] {I J H : Type} [Fintype I] [Fintype J] [Fintype H]
    {Z B : Finset (Site L)} {A D : ℝ}
    {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]


variable {U : Site L → J → I → ℝ} {T : Family L Unit I} {ψ : Wave (Site L)}
    {d : Site L → ℝ} {g : J → Site L → ℝ} {f : Site L → ℝ}

def cover (Z : Finset (Site L)) (f d : Site L → ℝ) (D : ℝ) :=
  0 ≤ D ∧ (∀ q, 0 ≤ d q) ∧ ∃ w : Site L → ℝ, (∀ a, 0 ≤ w a) ∧
    (∑ a, w a ≤ D * Z.card) ∧ ∀ a q, f q ≠ 0 → a+q ∈ Z → 1 ≤ w a * d q

def price (ψ : Wave (Site L)) (f d : Site L → ℝ) :=
  ∑ q, d q * ((f q)^2*‖mode q ψ‖^2)

def input (ψ : Wave (Site L)) (f : Site L → ℝ) (q : Site L) :=
  (f q:ℂ) • dyed (mode q ψ)

theorem input_synthesis (ψ : Wave (Site L)) (f : Site L → ℝ) (x : Site L) :
    synthesize (input ψ f) x = dyed (lower (packet f x) ψ) := by
  simp only [synthesize,input,packet_apply,dyed,map_sum,map_smul,smul_smul,mul_comm (plane _ _)]

theorem input_cost (ψ : Wave (Site L)) (f d : Site L → ℝ) :
    ∑ q, d q * ‖input ψ f q‖^2 = price ψ f d := by
  simp only [input,norm_smul,Complex.norm_real,Real.norm_eq_abs,dyed,
    Color.split_norm (Color.flat_valid Bool _),mul_pow,sq_abs,price]

theorem extra_one (hz : 0 < (Z.card:ℝ)) (hU : span U A) (hm : Free T)
    (ψ : Wave (Site L)) (hc : cover Z f d D) :
    ∑ x, ∑ j, ‖acted (blur Z U) T x () j (dyed (lower (packet f x) ψ))‖^2 ≤
      D*A*price ψ f d := by
  have ha := (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _).trans (hU 0)
  obtain ⟨_,hd,w,hw,hd',hh⟩ := hc
  have hv : covers Z (input ψ f) w d :=
    ⟨hw,hd,fun a q he hq => hh a q (fun h => he (by simp [input,h])) hq⟩
  have he := local_parseval hz hv hU (flat_stable hm) ha hd'
  simp_rw [input_synthesis,input_cost] at he
  exact he

theorem extra_cost (hz : 0 < (Z.card:ℝ)) (hU : span U A) (hm : Free T)
    (ψ : Wave (Site L)) (hc : ∀ j, cover Z (g j) d D) :
    extra (copy false (packets g)) (fun x i j => acted (blur Z U) T x i j (dyed ψ)) ≤
      D*A*∑ j, price ψ (g j) d := by
  have hh := separation hm (blur Z U) g
  simp only [extra,Fintype.sum_unique,hh _ _ _ _ _]
  simp only [copy,packets,dyed,Color.flat_erase]
  conv => lhs;arg 2;ext x;rw [sum_comm]
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun j _ => extra_one hz hU hm ψ (hc j)

theorem shifted_bound (hz : 0 < (Z.card:ℝ)) (hU : span U A) (hm : Free T)
    (hu : ‖ψ‖ = 1) (f : Site L → ℝ) (hc : ∀ j, cover Z (g j) d D)
    {a : ℝ} (ha : 0 ≤ a) (hg : ∀ x, RowBound (packets g x) a) :
    (line (acted (blur Z U) T) ψ f g)^2 ≤
      Spectral.mass ψ f * (2*a*(A*volume L) + D*A*∑ j, price ψ (g j) d) := by
  let X := acted (blur Z U) T
  let F (_ : Unit) := f
  have he := Dual.transfer (dyed ψ) (copy false (packets F))
    (fun x i j => X x i j (dyed ψ)) (a:=Fintype.card Bool*a)
    (g:=copy false (packets g)) (fun x => row_color (hg x) false)
  have hc₀ : B (dyed ψ) (copy false (packets F)) (copy false (packets g))
      (fun x i j => X x i j (dyed ψ)) = line X ψ f g := by
    simp only [line,B,Fintype.sum_unique,copy,dyed,Color.flat_erase,packets,F,bill_rank]
    rw [sum_comm]
  rw [hc₀,Fintype.card_bool,Nat.cast_ofNat,dyed,copy_D,packet_D,Fintype.sum_unique] at he
  exact he.trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
    (square_charge (hU.blurred hz) hm hu) (by positivity)) (extra_cost hz hU hm ψ hc))
    (mass_nonneg ψ f))

end Lens
end Moat
