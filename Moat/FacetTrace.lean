module

public import Moat.FacetUnified

/-! # Telescoping the symmetric detector to full momentum space
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Facet

open Moat.Chords Moat.Side Moat.Window Moat.Spectral Moat.Localized Moat.Dual
variable {L : ℕ} [NeZero L] {k l q P : Site L} {t σ d u v D p : ℝ}
variable {N : ℕ} {ψ : Wave (Site L)} {rep : Repulsion} {Z Y S T R B : Finset (Site L)}
    {a b e r h : ℝ}
local notation "𝑉" => volume L
variable {M : Family L (CenterIndex d) (CenterIndex d)}
variable {w : ℝ} {i j : CenterIndex d} {k' l' : Site L}
variable {m n : ℕ} {G : ℕ → ℝ}
open Moat.Crest

theorem accumulate {K : Square L} {A : ℝ} (hψ : State rep N ψ) (hk : Symmetric K)
    (hh : 0 < h) (hA : 0 ≤ A) (j : ℕ)
    (hc : ∀ i : ℕ, i ≤ j → Charged K ψ (shell L (4^i*h)) (A*(4^i*h))) :
    |level K (4^j*h)| ≤ A*(h*√N+8*j*√(kinetic ψ)) := by
  induction j with
  | zero =>
    have he := hc 0 le_rfl
    simp only [pow_zero,one_mul,Nat.cast_zero,mul_zero,zero_mul,add_zero] at he ⊢
    rw [level,←mul_assoc]
    exact (he _ _ (subset_refl _) (subset_refl _)).trans
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (occ_le hψ _)) (by positivity))
  | succ j ih =>
    have ht : 0 < 4^j*h := by positivity
    have he := hc (j+1) le_rfl
    rw [pow_succ',mul_assoc] at he ⊢
    have hs := he.step hk (by positivity) ht
    have hx := ih (fun i hi => hc i (by omega))
    refine (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub ..).trans hs)).trans
      ((add_le_add le_rfl hx).trans_eq ?_)
    push_cast
    field_simp
    ring

def traceCost (ψ : Wave (Site L)) (N j : ℕ) (d p h a : ℝ) :=
  budget L N j d p a*(h*√N+8*j*√(kinetic ψ))

theorem trace (f : Balance d p b h a) (hσ : σ^2 = 1) (hψ : State .hard N ψ) (hM : Free M)
    (hL : 10^11 ≤ h*L) (hN : (N:ℝ) ≤ h*𝑉) (j : ℕ) (hj : 3 ≤ 4^j*h) (hj' : 4^j*h ≤ 12) :
    tracePair ψ M (beams L σ d (4^j*h)) (beams L σ d (4^j*h)) ≤ traceCost ψ N j d p h a := by
  have hx := f.scales hσ
  have ha : a ≤ 1 := f.ap.trans f.step
  obtain ⟨G,hG⟩ := choose_angles L hx
  obtain ⟨m,hm⟩ := Slant.fit f.hh (f.ha'.trans ha) hL
  obtain ⟨n,hn⟩ := Slant.fit f.ha ha (hL.trans
    (mul_le_mul_of_nonneg_right f.ha' (Nat.cast_nonneg _)))
  obtain ⟨Z,hz⟩ := padded_exists (L:=L) f.hh (by linarith [f.ha'])
  have hl : 1 ≤ h*L := by linarith
  have he := accumulate hψ (symmetric ψ M σ p Z (fun g => Slant.box L (G g) m n)) f.hh
    (budget_pos L N j f.hd f.hp f.ha) j (by
      intro i hi
      have ht : 4^i*h ≤ 4^j*h := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) hi) f.hh.le
      exact (unified f hσ hψ hM hG hm hn hz hl hN i (ht.trans hj')).increase
        (mul_le_mul_of_nonneg_right (budget_mono f L N hi)
          (mul_nonneg (by positivity) f.hh.le)))
  rw [level,shell_full L hj,full hψ M σ f.hp,model_rect] at he
  unfold beams
  rw [shell_full L hj]
  exact (abs_le.mp he).2

end Facet
end Moat
