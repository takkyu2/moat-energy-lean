module

public import Moat.KelpPacket

/-! # Uniform enlargement over translates of the four-frequency grid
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

def offset (L : ℕ) [NeZero L] : Fin 9 → Verbena.Index L :=
  ![0, (ex L,0,0,0), (ey L,0,0,0), (0,ex L,0,0), (0,ey L,0,0),
    (0,0,ex L,0), (0,0,ey L,0), (0,0,0,ex L), (0,0,0,ey L)]

theorem directions (h : 𝑬 y) : ∃ i, offset L i = y := by
  rcases y with ⟨k,p,q,u⟩
  simp only [Verbena.Step,Verbena.Out,Skein.Step,Skein.Out,Skein.Ax,
    show (0 : Skein.Index L) = (0,0,0) from rfl,show (0 : Site L × Site L) = (0,0) from rfl,
    Prod.mk.injEq] at h
  rcases h with ⟨rfl|rfl,rfl,rfl,rfl⟩|⟨rfl,⟨rfl|rfl,rfl,rfl⟩|⟨rfl,⟨rfl|rfl,rfl⟩|⟨rfl,rfl|rfl⟩⟩⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨4,rfl⟩
  · exact ⟨5,rfl⟩
  · exact ⟨6,rfl⟩
  · exact ⟨7,rfl⟩
  · exact ⟨8,rfl⟩

def expand (G : 𝑿 → 𝑲 → ℝ) : ℕ → 𝑿 → 𝑲 → ℝ
  | 0 => G
  | n+1 => fun x m => ∑ i, expand G n (x-offset L i) m

theorem expand_pos (h : ∀ x m, 0 ≤ G x m) (n : ℕ) (x : 𝑿) (m : 𝑲) :
    0 ≤ expand G n x m := by
  induction n generalizing x with
  | zero => exact h x m
  | succ n ih => exact sum_nonneg fun _ _ => ih _

theorem reachable (h : ∀ x m, 0 ≤ G x m) (hy : Reach 𝑬 n x y) (m : 𝑲) :
    G y m ≤ expand G n x m := by
  induction n generalizing x with
  | zero => rw [show y=x from hy];exact le_rfl
  | succ n ih =>
    have he : ∃ i, Reach 𝑬 n (x-offset L i) y := by
      rcases hy with h₀|⟨u,hu,h₀⟩
      · exact ⟨0,by rw [show offset L 0 = 0 from rfl,sub_zero];exact h₀⟩
      obtain ⟨i,rfl⟩ := directions hu
      exact ⟨i,h₀⟩
    obtain ⟨i,hi⟩ := he
    rw [expand]
    exact (ih hi).trans (single_le_sum (f:=fun j => expand G n (x-offset L j) m)
      (fun _ _ => expand_pos h ..) (mem_univ i))

theorem expand_row (h : ∀ x, (∑ m, G x m) ≤ B) (n : ℕ) (x : 𝑿) :
    (∑ m, expand G n x m) ≤ 9^n*B := by
  induction n generalizing x with
  | zero => simpa only [expand,pow_zero,one_mul] using h x
  | succ n ih =>
    simp only [expand]
    rw [sum_comm]
    exact (sum_le_sum fun i _ => ih (x-offset L i)).trans_eq (by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,pow_succ];push_cast;ring)

theorem expand_column (h : ∀ K m, (∑ z : 𝒀, G (K,z) m) ≤ B) (n : ℕ) (K m : 𝑲) :
    (∑ z : 𝒀, expand G n (K,z) m) ≤ 9^n*B := by
  induction n generalizing K with
  | zero => simpa only [expand,pow_zero,one_mul] using h K m
  | succ n ih =>
    simp only [expand]
    rw [sum_comm]
    have hh (i : Fin 9) : (∑ z : 𝒀, expand G n ((K,z)-offset L i) m) ≤ 9^n*B := by
      refine le_trans (le_of_eq ?_) (ih (K-(offset L i).1))
      exact Equiv.sum_comp (Equiv.subRight (offset L i).2)
        (fun z => expand G n (K-(offset L i).1,z) m)
    exact (sum_le_sum fun i _ => hh i).trans_eq (by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,pow_succ];push_cast;ring)

end Kelp
end Moat
