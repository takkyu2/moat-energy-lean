module

public import Moat.AzaleaContact
public import Moat.SkeinKinetic

/-! # Four annihilations and the exact cancellation of a local pair
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Ginkgo
open Moat.Mirror Moat.Spectral Moat.Skein Moat.Aegis
variable {L : ℕ} [NeZero L] {I E : Type} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {k u l p v P : Site L} {r a σ : ℝ} {S : Finset (Site L)} {ψ : Wave (Site L)}
local notation "𝑿" => Wave (Space I (Site L))
local notation "𝑽" => volume L
local notation "𝑲" => Site L

def legs (ψ : Wave 𝑲) (k u l v : 𝑲) := mode v (PairLog.legs ψ k u l)

def total (f : 𝑲 → 𝑲 → 𝑲 → 𝑲 → ℝ) := ∑ k, ∑ u, ∑ l, ∑ v, f k u l v

def pairing (B G : 𝑲 → 𝑲 → 𝑲 → 𝑲 → E) :=
  total (fun k u l v => (⟪B k u l v,G k u l v⟫_ℂ).re)

def four (r : ℝ) (B : 𝑲 → 𝑲 → 𝑲 → 𝑲 → 𝑿) (ψ : Wave 𝑲) :=
  pairing B (fun k u l v => record I r (legs ψ k u l v)) / (L:ℝ) / 𝑽

def send (m : 𝑲 → 𝑲 → ℝ) (B : 𝑲 → 𝑲 → 𝑲 → E) (k u l v : 𝑲) :=
  (m l v:ℂ) • B k u (l+v)

theorem swap (ψ : Wave 𝑲) (k u l v : 𝑲) :
    legs ψ k u l v = legs ψ k u v l := mode_comm _ _ _

theorem cycle (ψ : Wave 𝑲) (k u l v : 𝑲) :
    legs ψ k u l v = legs ψ u l v k := by
  unfold legs PairLog.legs
  rw [mode_comm ψ k u,mode_comm (mode u ψ) k l,mode_comm (mode l (mode u ψ)) k v]

theorem sum_zero (h : Fits .hard ψ) (k u P : 𝑲) :
    ∑ l, legs ψ k u l (P-l) = 0 := by
  have hh (l : 𝑲) : legs ψ k u l (P-l) = mode u (mode k (mode (P-l) (mode l ψ))) := by
    rw [cycle,cycle]; rfl
  simp only [hh,←map_sum,Azalea.vanish h,map_zero]

theorem contact (h : Fits .hard ψ) (r : ℝ) (B : 𝑲 → 𝑲 → 𝑲 → 𝑿) :
    four r (send (fun _ _ => 1) B) ψ = 0 := by
  have hh (k u : 𝑲) :
      ∑ l, ∑ v, (⟪B k u (l+v),record I r (legs ψ k u l v)⟫_ℂ).re = 0 := by
    have he (l P : 𝑲) : l+(P-l) = P := by abel
    calc
      _ = ∑ l, ∑ P, (⟪B k u (l+(P-l)),record I r (legs ψ k u l (P-l))⟫_ℂ).re := by
        exact sum_congr rfl fun l _ => (Equiv.subRight l).sum_comp
          (fun v => (⟪B k u (l+v),record I r (legs ψ k u l v)⟫_ℂ).re) |>.symm
      _ = 0 := by
        rw [sum_comm]
        simp only [he,←Complex.re_sum,←inner_sum,←map_sum,sum_zero h,map_zero,
          inner_zero_right,Complex.zero_re,sum_const_zero]
  simp only [four,pairing,total,send,Complex.ofReal_one,one_smul,hh,sum_const_zero,zero_div]

end Ginkgo
end Moat
