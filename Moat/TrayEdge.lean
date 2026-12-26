module

public import Moat.TraySquare

/-! # The two boundary strips pay for a normalized lattice difference
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tray

open Moat.Skein Moat.Chords
variable {L : ℕ} [NeZero L] {I J H : Type} [Fintype I] [Fintype J] [Fintype H]
    {x y z u : Index L} {n : ℕ} {a b d t B C D σ : ℝ}
    {E F G : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G]
    {A : Index L → E} {R : Index L → F} {P : E → Prop} {Q : F → Prop}
local notation "𝑉" => volume L

variable {w : ℝ} {m : ℕ} {Z : Finset (Site L)} {v k : Site L}
    {W : Site L → I → ℝ} {ρ : Index L → Site L}

theorem boundary (hm : m ≤ L) (hv : Ax v) (k : Site L) :
    ∃ α β : ZMod L → Site L, ∀ f : Site L → ℝ,
      (∑ z ∈ square L m ×ˢ square L m, (f (k+z)-f (k-v+z))) =
      ∑ j ∈ square L m, (f (α j)-f (β j)) := by
  have he (z : Site L) : k-v+z = k+(z-v) := by abel
  rcases hv with rfl|rfl
  · refine ⟨fun j => k+((m:ZMod L)-1,j),fun j => k+(-1,j),fun f => ?_⟩
    simp_rw [he]
    exact edge_x hm (fun z => f (k+z))
  refine ⟨fun j => k+(j,(m:ZMod L)-1),fun j => k+(j,-1),fun f => ?_⟩
  simp_rw [he]
  exact edge_y hm (fun z => f (k+z))

theorem edge_sum (hm : m ≤ L) (h : ∀ k, Ball B (W k)) (α β : ZMod L → Site L) :
    ∑ i, (∑ j ∈ square L m, (W (α j) i-W (β j) i))^2 ≤ (m:ℝ)^2*(4*B) := by
  have hh (i : I) : (∑ j ∈ square L m, (W (α j) i-W (β j) i))^2 ≤
      (m:ℝ)*∑ j ∈ square L m, (W (α j) i-W (β j) i)^2 := by
    simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,square_card hm] using
      sum_mul_sq_le_sq_mul_sq (square L m) (fun _ => (1:ℝ)) (fun j => W (α j) i-W (β j) i)
  refine (sum_le_sum fun i _ => hh i).trans ?_
  rw [←mul_sum,sum_comm,sq (m:ℝ),mul_assoc (m:ℝ) (m:ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hv (j : ZMod L) : ∑ i, (W (α j) i-W (β j) i)^2 ≤ 4*B := by
    have hn : Ball B (-W (β j)) := by simpa only [Ball,Pi.neg_apply,neg_sq] using h (β j)
    simpa only [Ball,Pi.add_apply,Pi.neg_apply,sub_eq_add_neg] using
      ball_quad.join (h (α j)) hn
  simpa only [sum_const,nsmul_eq_mul,square_card hm] using
    sum_le_sum (s:=square L m) fun j _ => hv j

def rise (d : ℝ) (v : Site L) (W : Site L → I → ℝ) (k : Site L) (i : I) :=
  1/d * (W k i-W (k-v) i)

theorem positive_edge (hm : m ≤ L) (hp : 0 < (m:ℝ)) (hd : 0 < d) (hh : 2 ≤ d*m)
    (h : ∀ k, Ball B (W k)) (hv : Ax v) (k : Site L) :
    Ball B (rise d v (Trio.smooth (square L m ×ˢ square L m) W) k) := by
  obtain ⟨α,β,he⟩ := boundary hm hv k
  have he' (i : I) : rise d v (Trio.smooth (square L m ×ˢ square L m) W) k i =
      (∑ j ∈ square L m, (W (α j) i-W (β j) i)) / (d*m^2) := by
    rw [rise,Trio.smooth,Trio.smooth,Lens.blur,Lens.blur,←sub_div,←sum_sub_distrib,
      card_product,square_card hm,Nat.cast_mul]
    simp only [Trio.row]
    rw [he (fun z => W z i)]
    ring
  simp only [Ball,he',div_pow,←sum_div]
  rw [div_le_iff₀ (by positivity)]
  refine (edge_sum hm h α β).trans ?_
  have hb : 0 ≤ B := le_trans (sum_nonneg fun _ _ => sq_nonneg _) (h k)
  have hd' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hh 2
  linarith only [mul_le_mul_of_nonneg_left hd' (by positivity : 0 ≤ B*m^2)]

end Tray
end Moat
