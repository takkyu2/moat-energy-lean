module

public import Moat.KelpGate

/-! # Use exact total momentum to count the twelve placements only once
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Kelp

open Moat.Chords Moat.Spectral Moat.Atlas Moat.Saffron
open Moat.Tray (Ball Sq)
variable {L : ℕ} [NeZero L] {k u l v m P K z : Site L} {o : Bool}
    {C D w t r a b h θ δ x₀ α B σ R e d : ℝ} {n : ℕ}
    {W X S Z : Finset (Site L)} {μ : Site L → ℝ}
    {β : Transfer.Point → ℝ} {F : Site L → Site L → Site L → ℝ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
local notation "𝑲" => Site L
local notation "𝑽" => volume L
local notation "𝑱" => Axial.Label L
local notation "𝑿" => Verbena.Index L
local notation "𝑬" => Verbena.Step
local notation "𝜇" => Fennel.kernel L w
variable {ρ χ τ ν : Verbena.Index L → Site L} {x y : Verbena.Index L}
    {H : Axial.Label L → Site L → ℝ}
set_option maxHeartbeats 900000
set_option exponentiation.threshold 6000

open Moat.Verbena (last)
local notation "𝑫" => (fun m => Dill.blend (Cloud.part L t) 12 (Dill.raw C w θ β o m))
local notation "𝑨" => (𝑲 × 𝑱)
variable {Q : Site L → Site L × Axial.Label L → E}

variable {A : Family L} {G : Verbena.Index L → Site L → ℝ}
local notation "𝒀" => Skein.Index L
local notation "𝝨" => (fun x : 𝑿 => Ginkgo.square (last x) (second x) (third x) (fourth x))

open Moat.Ginkgo (prop total orbit)
variable {J : Site L → Site L → Site L → Site L → ℝ}

def mask (σ : ℝ) (K k u l v : 𝑲) :=
  if K = k+(u+l+v) then prop σ k u l v else 0

omit [NeZero L] in
theorem mask_first (σ : ℝ) (K k u l v : 𝑲) :
    mask σ K u l v k = mask σ K k u l v := by
  rw [mask,mask,Ginkgo.prop_cycle,show u+(l+v+k)=k+(u+l+v) by abel]

omit [NeZero L] in
theorem mask_last (σ : ℝ) (K k u l v : 𝑲) :
    mask σ K k l v u = mask σ K k u l v := by
  simp only [mask,show l+v+u=u+l+v by abel,prop,
    show Ginkgo.square k l v u = Ginkgo.square k u l v by unfold Ginkgo.square; ring]

theorem orbit_mask (σ : ℝ) (K : 𝑲) (J : 𝑲 → 𝑲 → 𝑲 → 𝑲 → ℝ) :
    total (fun k u l v => mask σ K k u l v * orbit J k u l v) =
      12*total (fun k u l v => mask σ K k u l v * J k u l v) := by
  have hh (k u l v : 𝑲) : mask σ K k u l v * Ginkgo.inside J k u l v =
      Ginkgo.inside (fun k u l v => mask σ K k u l v * J k u l v) k u l v := by
    simp only [Ginkgo.inside,mul_add,mask_last σ K k l v u,mask_last σ K k u l v]
  rw [←Ginkgo.orbit_sum]
  refine congrArg total (funext fun k => funext fun u => funext fun l => funext fun v => ?_)
  simp only [orbit,Ginkgo.turns,mul_add,←hh,mask_first σ K l v k u,mask_first σ K u l v k,
    mask_first σ K k u l v]

theorem by_first (σ : ℝ) (K : 𝑲) (J : 𝑲 → 𝑲 → 𝑲 → 𝑲 → ℝ) :
    total (fun k u l v => mask σ K k u l v * J k u l v) =
      ∑ z : 𝒀, energy σ (K,z) * J (last (K,z)) z.1 z.2.1 z.2.2 := by
  have hr := Ginkgo.rotate (fun k u l v => mask σ K v k u l * J v k u l)
  rw [hr,total,Fintype.sum_prod_type (α₁:=𝑲)]
  refine sum_congr rfl fun u _ => ?_
  rw [Fintype.sum_prod_type (α₁:=𝑲)]
  refine sum_congr rfl fun l _ => sum_congr rfl fun v _ => ?_
  have he (k : 𝑲) : K = k+(u+l+v) ↔ k=K-(u+l+v) := by rw [eq_sub_iff_add_eq,eq_comm]
  simp only [mask,he,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
  rfl

theorem by_last (σ : ℝ) (K : 𝑲) (J : 𝑲 → 𝑲 → 𝑲 → 𝑲 → ℝ) :
    total (fun k u l v => mask σ K k u l v * J k u l v) =
      ∑ k, ∑ u, ∑ l, prop σ k u l (K-(k+u)-l)*J k u l (K-(k+u)-l) := by
  refine sum_congr rfl fun k _ => sum_congr rfl fun u _ => sum_congr rfl fun l _ => ?_
  have he (v : 𝑲) : K = k+(u+l+v) ↔ v=K-(k+u)-l := by
    rw [eq_sub_iff_add_eq,eq_sub_iff_add_eq,eq_comm,show k+(u+l+v)=v+l+(k+u) by abel]
  simp only [mask,he,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]

theorem fiber (σ : ℝ) (A : Family L) (K m : 𝑲) :
    (∑ z : 𝒀, mass σ A (K,z) m) =
      12*∑ k, ∑ u, (∑ l, prop σ k u l (K-(k+u)-l))*gate A K m k u := by
  have he := orbit_mask σ K (fun k u _ _ => gate A K m k u)
  rw [by_first,by_last] at he
  simp only [sum_mul]
  exact he

end Kelp
end Moat
