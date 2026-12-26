module

public import Moat.Packet

/-! # A product rule controlling both norms of the moat kernel
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace HC
variable {L M K : ℕ} [NeZero L]

def increment (u v : Site L → ℂ) (d : Site L) :=
  (fun x => u (x+d)) * delta d v

omit [NeZero L] in
theorem stencil_mul (u v : Site L → ℂ) :
    stencil (u*v) = (stencil u)*v +
      (1/2 : ℂ) • (increment u v (ex L) + increment u v (-ex L) +
        increment u v (ey L) + increment u v (-ey L)) := by
  funext x
  simp only [stencil,increment,delta,Pi.mul_apply,Pi.smul_apply,Pi.add_apply,
    sub_eq_add_neg,smul_eq_mul]
  ring

omit [NeZero L] in
theorem bound_stencil_mul (N : (Site L → ℂ) → ℝ)
    (hadd : ∀ f g, N (f+g) ≤ N f + N g) (hsm : ∀ (z : ℂ) f, N (z • f) = ‖z‖ * N f)
    {u v : Site L → ℂ} {a : ℝ}
    (h : N (stencil u * v) ≤ a)
    (hd : ∀ d, Step d → N (increment u v d) ≤ a) :
    N (stencil (u*v)) ≤ 3*a := by
  let f := increment u v
  have hb : N (f (ex L) + f (-ex L) + f (ey L) + f (-ey L)) ≤ a+a+a+a :=
    (hadd _ _).trans (add_le_add ((hadd _ _).trans (add_le_add ((hadd _ _).trans
      (add_le_add (hd _ (.inl rfl)) (hd _ (.inr (.inl rfl))))) (hd _ (.inr (.inr (.inl rfl))))))
      (hd _ (.inr (.inr (.inr rfl)))))
  rw [stencil_mul]
  refine (hadd _ _).trans ?_
  rw [hsm,norm_div,norm_one,Complex.norm_ofNat]
  dsimp [f] at hb
  linarith

theorem envelope_size {u v : Site L → ℂ} {A B w : ℝ}
    (hA : 0 ≤ A) (hw : 0 ≤ w)
    (hu : rms u ≤ A) (hv : rms v ≤ B) (hg : rms (stencil u) ≤ A*w)
    (hd : ∀ d, Step d → rms (delta d v) ≤ B*w) :
    size (stencil (u*v)) ≤ 3*(A*B*w) := by
  refine bound_stencil_mul size size_add size_smul ?_ ?_
  · refine (size_mul _ _).trans ((mul_le_mul hg hv (rms_nonneg _) (by positivity)).trans_eq ?_)
    ring
  · intro d h
    have hs : rms (fun x => u (x+d)) ≤ A := (rms_equiv u (Equiv.addRight d)).trans_le hu
    exact (size_mul _ _).trans ((mul_le_mul hs (hd _ h) (rms_nonneg _) hA).trans_eq
      (by ring))

theorem envelope_rms {u v : Site L → ℂ} {A w : ℝ}
    (hw : 0 ≤ w) (hu : rms u ≤ A) (hv : ∀ x, ‖v x‖ ≤ 1)
    (hg : rms (stencil u) ≤ A*w) (hd : ∀ d, Step d → ∀ x, ‖delta d v x‖ ≤ w) :
    rms (stencil (u*v)) ≤ 3*(A*w) := by
  refine bound_stencil_mul rms rms_add rms_smul ?_ ?_
  · exact (rms_mul zero_le_one hv).trans (by rw [mul_one]; exact hg)
  · intro d h
    have hs : rms (fun x => u (x+d)) ≤ A := (rms_equiv u (Equiv.addRight d)).trans_le hu
    exact (rms_mul hw (hd _ h)).trans (mul_le_mul_of_nonneg_right hs hw)

theorem envelope_exists (h : L = 64 * M * K) (hM : 0 < M) (hK : 0 < K) :
    ∃ u : Site L → ℂ, (∃ r : ℝ, 1/2 ≤ r ∧ u (ex L) = r) ∧
      (∀ x, u (-x) = u x) ∧ (∀ x, ‖u x‖ ≤ 1) ∧
      rms u ≤ 64 * √M ∧ size u ≤ 4096 * M * √M ∧
      rms (stencil u) ≤ 192 * √M / M ∧ size (stencil u) ≤ 12288 * √M := by
  obtain ⟨S,hS,hs⟩ := moat_strip h hM hK
  obtain ⟨Q,hQ,hq⟩ := low_patch h hM
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
  have hS' : 0 < S.card := by rw [hS]; positivity
  have hQ' : 0 < Q.card := by rw [hQ]; positivity
  have hsL : (L : ℝ)^2 ≤ (64 * √M)^2 * S.card := by
    rw [hS,h,mul_pow 64,sq_sqrt hM'.le]
    push_cast
    exact le_of_eq (by ring)
  have hqL : (L : ℝ)^2 ≤ (64 * M : ℝ)^2 * Q.card := by
    rw [hQ,h]
    push_cast
    exact le_of_eq (by ring)
  have hr := packet_rms hS' (by positivity) hsL
  have hw := packet_rms hQ' (by positivity) hqL
  have hg := packet_stencil hS' (by positivity : 0 ≤ (1:ℝ)/M) (by positivity) hsL
    (fun k hk => (hs k hk).2)
  have hd (d : Site L) (h : Step d) := packet_delta hQ' (by positivity : 0 ≤ (1:ℝ)/M)
    (by positivity) hqL (fun k hk => (hq k hk).2 d h)
  refine ⟨packet S * packet Q,?_,?_,?_,?_,?_,?_,?_⟩
  · obtain ⟨x,hx,hx'⟩ := packet_ex hS' (fun k hk => (hs k hk).1)
    obtain ⟨y,hy,hy'⟩ := packet_ex hQ' (fun k hk => (hq k hk).1)
    exact ⟨x*y,by nlinarith,by rw [Pi.mul_apply,hx',hy',Complex.ofReal_mul]⟩
  · intro x; simp [packet_neg]
  · intro x
    rw [Pi.mul_apply,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (packet_norm hQ' _)).trans (packet_norm hS' _)
  · exact (rms_mul zero_le_one (packet_norm hQ')).trans (by rw [mul_one]; exact hr)
  · refine (size_mul _ _).trans ((mul_le_mul hr hw (rms_nonneg _) (by positivity)).trans_eq ?_)
    ring
  · refine (envelope_rms (by positivity) hr (packet_norm hQ') hg
      (fun d hh => (hd d hh).2)).trans_eq ?_
    ring
  · refine (envelope_size (by positivity) (by positivity) hr hw hg
      (fun d hh => (hd d hh).1)).trans_eq ?_
    field_simp
    ring

end HC
end Moat
