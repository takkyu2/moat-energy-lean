module

public import Moat.RelayNormal

/-! # A componentwise phase-volume bound paid only once
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Relay
open Moat.Dual Moat.Spectral Moat.Localized Moat.Aperture Moat.Chords Moat.Across

variable {L : ℕ} [NeZero L] {I J A X : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype X]
    {D C r d t a b : ℝ} {v : Site L → I → Ink L}
    {M : Family L Unit I} {ψ : Wave (Site L)} {N : ℕ} {rep : Repulsion}
    {p f : I → Site L → ℝ} {g : Site L → ℝ}


theorem component {g : Unit → Site L → ℝ} {p : Site L → ℝ} (v : Site L → Unit → Ink L)
    (hp : ∀ k, 0 ≤ p k)
    (he : ∀ P, phaseVolume (fun _ : Unit => p) (fun _ : Unit => g) P ≤ C) :
    commForm (packet p) (frequencies g) v ≤
      2 / volume L * (C * ∑ P, profile v P) := by
  have hv := volume_pos L
  rw [comm_eval]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hh := across_total (fun (_ : Unit) k q => p k * ‖fourier (blend g q v) (k+q)‖^2)
  simp only [Fintype.sum_unique,sub_add_cancel] at hh
  rw [hh,mul_sum]
  refine sum_le_sum fun P _ => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (he P)
    (sum_nonneg fun _ _ => sq_nonneg _))
  simp only [phaseVolume,Fintype.sum_unique,sum_mul]
  refine sum_le_sum fun q _ => ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa only [Fintype.sum_unique] using blend_sq g v q P) (hp _)

def col (v : Site L → I → Ink L) (i : I) (x : Site L) (_ : Unit) := v x i

theorem columns (v : Site L → I → Ink L) (P : Site L) :
    ∑ i, profile (col v i) P = profile v P := by
  simp only [col,profile,Fintype.sum_unique]

theorem comm_sum {g : Unit → Site L → ℝ}
    (hp : ∀ i k, 0 ≤ p i k)
    (he : ∀ i P, phaseVolume (fun _ : Unit => p i) (fun _ : Unit => g) P ≤ C)
    (hc : 0 ≤ C) (hv : ∀ x, ∑ i, ‖v x i‖^2 ≤ 1) :
    ∑ i, commForm (packet (p i)) (frequencies g) (col v i) ≤ 2*C := by
  have hV := volume_pos L
  refine (sum_le_sum fun i _ => component _ (hp i) (he i)).trans ?_
  rw [←mul_sum,←mul_sum,sum_comm]
  simp_rw [columns]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (profile_sum v hv) hc)
    (by positivity : 0 ≤ 2/volume L)).trans_eq (by field_simp)

theorem cost {p₀ : Site L → ℝ} (hm : Free M) (hu : ‖ψ‖ = 1)
    (hp : ∀ i k, 0 ≤ p i k)
    (he : ∀ i P, phaseVolume (fun _ : Unit => p i) (fun (_ _ : Unit) => g) P ≤ C)
    (hc : 0 ≤ C) (hd : Coupling (packet p₀) D)
    (hb : ∀ i x y, ‖packet (p i) x y‖ = ‖packet p₀ x y‖) :
    ∑ i, energyForm (packet (p i))
      (output (frequencies (fun _ : Unit => g)) (col (view M ψ) i)) ≤
        2*C + D * Spectral.mass ψ g := by
  let u := frequencies (fun _ : Unit => g)
  have ha : Safe (fun x i => M x () i) (fun x _ => u x ()) :=
    safe hm (fun _ : I => g)
  have hh := normal (K:=fun i => packet (p i)) ha (dyed ψ) hd hb
  have hs := comm_sum hp he hc (view_bound hm hu)
  refine hh.trans (add_le_add hs (le_of_eq ?_))
  simp only [u,frequencies,copy,dyed,Color.flat_erase,
    Color.split_norm (Color.flat_valid Bool (Site L)),packets,packet_mass]

end Relay
end Moat
