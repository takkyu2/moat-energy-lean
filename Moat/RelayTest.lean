module

public import Moat.RelayPhase

/-! # Restricting the high-energy leg of a vector test to moving disks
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


theorem reverse {p₀ : Site L → ℝ} (hm : Free M) (hu : ‖ψ‖ = 1)
    (hp : ∀ i k, 0 ≤ p i k) (hf : ∀ i k, f i k ≠ 0 → 1 ≤ p i k)
    (he : ∀ i P, phaseVolume (fun _ : Unit => p i) (fun (_ _ : Unit) => g) P ≤ C)
    (hc : 0 ≤ C) (hd : Coupling (packet p₀) D)
    (hb : ∀ i x y, ‖packet (p i) x y‖ = ‖packet p₀ x y‖) :
    (line M ψ g f)^2 ≤ (2*C+D*Spectral.mass ψ g) * ∑ i, Spectral.mass ψ (f i) := by
  let e (i : I) := energyForm (packet (p i))
    (output (frequencies (fun _ : Unit => g)) (col (view M ψ) i))
  have ha (i : I) : 0 ≤ e i := by
    unfold e
    rw [energy_packet]
    exact sum_nonneg fun k _ => mul_nonneg (hp _ _) (sq_nonneg _)
  have hx (i : I) :
      (bill (Spectral.atom ψ (fun x => M x () i)) (rank g (f i)))^2 ≤
        e i * Spectral.mass ψ (f i) := by
    rw [show bill _ _ = _ from Record.P_swap ψ (fun x => M x () i) g (f i)]
    have hh := line_CS (fun x (_ _ : Unit) => M x () i) ψ (fun _ => g) (hp i) (hf i)
    simpa only [line,Fintype.sum_unique,Record.P,e,col,view] using! hh
  exact (cross_sum _ _ _ ha (fun i => mass_nonneg ..) hx).trans
    (mul_le_mul_of_nonneg_right (cost hm hu hp he hc hd hb) (sum_nonneg fun _ _ => mass_nonneg ..))

theorem shared (hd : 0 < d) (hd' : d ≤ 1/8) (hl : 4 ≤ d*L) :
    ∃ p : Site L → Site L → ℝ, (∀ i, Reproduces d i (p i)) ∧
      ∀ i x y, ‖packet (p i) x y‖ = ‖packet (p 0) x y‖ := by
  obtain ⟨Z,hz,hs,hw,_⟩ := shift_box (L:=L) (by positivity : 0 < d/4) (by linarith)
    (by linarith)
  refine ⟨pad Z (disk L (4*d)),?_,fun i x y => by rw [pad_norm,pad_norm]⟩
  intro i
  refine ⟨fun k => ⟨pad_nonneg ..,pad_le hz _ _ _⟩,fun _ => pad_center hz hs,
    fun _ => pad_support hs,coupling hz (by norm_num) ?_ i⟩
  have hv := volume_pos L
  have hh := pow_le_pow_left₀ (sqrt_nonneg _) hw 2
  rw [sq_sqrt (by positivity)] at hh
  field_simp at hh
  refine (disk_card (by positivity : 0 < 4*d) (by linarith) (by linarith : 1 ≤ 4*d*L)).trans ?_
  linarith only [hh,hz]

theorem remote (hu : ‖ψ‖ = 1) (hm : Free M)
    (center : I → Site L) (hf : ∀ i k, f i k ≠ 0 → gap k (center i) ≤ d)
    (hg : UnitMask g) (he : ∀ q, g q ≠ 0 → q ∈ shell L t)
    (ht : 0 < t) (ht' : t ≤ 1/100) (htd : t ≤ d)
    (hd : d ≤ 1/8) (hL : 1 ≤ t*L) (hl : 4 ≤ d*L) :
    (line M ψ g f)^2 ≤
      (3456*d*t*volume L+1024*Spectral.mass ψ g) * ∑ i, Spectral.mass ψ (f i) := by
  obtain ⟨p,hp,hb⟩ := shared (ht.trans_le htd) hd hl
  have hv := volume_pos L
  have h₀ := ht.trans_le htd
  rw [show 3456*d*t*volume L = 2*(1728*d*t*volume L) by ring]
  exact reverse (p:=p ∘ center) hm hu (fun i k => ((hp (center i)).1 k).1)
    (fun i k hk => (hp (center i)).2.1 _ (hf i k hk))
    (fun i => phase_bound (hp (center i)) hg he ht ht' htd hL)
    (by positivity) (hp 0).2.2.2 (fun i => hb (center i))

end Relay
end Moat
