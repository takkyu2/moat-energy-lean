module

public import Moat.PatchOuter

/-! # Recovery of a fractional radial cutoff from a central square
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Patchwork
open Moat.Chords Moat.Shear Moat.Fringe
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}
variable {F : Site L → Site L → J → ℝ} {i : J}
open Moat.Track
variable {H : ℕ} {Z S R : Finset (Site L)}
open Moat.Spectral Moat.Dual Moat.Localized
variable {Y : Finset (Site L)} {U : Site L → J → ℝ}
    {W : Site L → Site L → J → ℝ} {a b D : ℝ}
variable {N : ℕ} {σ : Repulsion} {ψ : Wave (Site L)}
    {M : Family L Unit J} {h E G : ℝ}
open Moat.Cloud
variable {X Y' : VectorMask L Unit J}

variable {K : Square L} {f : Site L → ℝ}

def trim (K : Square L) (f : Site L → ℝ) : Square L :=
  fun k q => rank f f k q * K k q

omit [NeZero L] in
theorem trim_sym (hk : Spectral.Symmetric K) (f : Site L → ℝ) :
    Spectral.Symmetric (trim K f) := by
  intro k q
  rw [trim,trim,hk k q,rank,rank,mul_comm (f k)]

theorem trim_rect (K : Square L) (f : Site L → ℝ) (S R : Finset (Site L)) :
    rect (trim K f) S R = bill K (rank (cut S f) (cut R f)) :=
  rect_bill K S R f f

theorem trim_charge (hc : Side.Charged K ψ (shell L t) G) (hg : 0 ≤ G)
    (hf : ∀ k, 0 ≤ f k ∧ f k ≤ 1) :
    Side.Charged (trim K f) ψ (shell L t) G := by
  intro S R hS hR
  have hu (Y : Finset (Site L)) (k : Site L) : 0 ≤ cut Y f k ∧ cut Y f k ≤ 1 := by
    rw [cut]
    split
    · exact hf k
    exact ⟨le_rfl,zero_le_one⟩
  have hv (Y U : Finset (Site L)) (hy : ∀ k ∈ U, cut Y f k ≠ 0) : U ⊆ Y :=
    fun k hk => by_contra fun hn => hy k hk (by simp [cut,hn])
  have ha : Fringe.fee ψ (cut S f) ≤ occ ψ S := by
    rw [Fringe.fee,occ]
    simp only [cut,ite_mul,zero_mul,←sum_filter,filter_mem_eq_inter,univ_inter]
    exact sum_le_sum fun k _ => mul_le_of_le_one_left (sq_nonneg _) (hf k).2
  have ho := occ_nonneg ψ S
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,trim_rect,mul_pow,sq_sqrt ho,mul_comm]
  refine le_trans (Fringe.fractional (C:=G^2) (hu S) (hu R) ?_)
    (mul_le_mul_of_nonneg_right ha (sq_nonneg _))
  intro U Y hs hr
  have he := pow_le_pow_left₀ (abs_nonneg _) (hc U Y ((hv _ _ hs).trans hS)
    ((hv _ _ hr).trans hR)) 2
  rwa [sq_abs,mul_pow,sq_sqrt (occ_nonneg ..),mul_comm (G^2)] at he

theorem trim_series (hk : Spectral.Symmetric K) (ht : 0 < t)
    (hG : 0 ≤ G) (hf : ∀ k, 0 ≤ f k ∧ f k ≤ 1)
    (h₁ : ∀ k, height k ≤ t → f k = 1) {j : ℕ}
    (h₂ : ∀ k, f k ≠ 0 → height k ≤ 4^j*t)
    (hc : ∀ u, t ≤ u → Side.Charged K ψ (shell L u) (G*u)) :
    |bill K (rank f f) - Spectral.level K t| ≤ 8*G*(√j*√(kinetic ψ)) := by
  have he := Glide.series (j:=j) ht hG (trim_sym hk f) (ψ:=ψ) (fun i _ =>
    trim_charge (hc _ (le_mul_of_one_le_left ht.le (one_le_pow₀ (by norm_num)))) (by positivity) hf)
  have hm : Spectral.level (trim K f) t = Spectral.level K t := by
    refine sum_congr rfl fun k hk => sum_congr rfl fun q hq => ?_
    rw [trim,rank,h₁ k (mem_shell.mp hk),h₁ q (mem_shell.mp hq),one_mul,one_mul]
  have hn : cut (shell L (4^j*t)) f = f := by
    funext k
    rw [cut]
    split
    · rfl
    rename_i h
    exact (not_ne_iff.mp fun hf => h (mem_shell.mpr (h₂ k hf))).symm
  rwa [hm,Spectral.level,trim_rect,hn] at he

theorem target_charge (hw : Data α η A C d F) (ha : h ≤ a) (ha' : a ≤ 1/20)
    (hh : 0 < h) (hl : 1 ≤ h*L) (hat : a ≤ t)
    (hψ : State σ N ψ) (hm : Free M) (hE : 0 ≤ E) (hn : bound N ψ h E) (he : E ≤ a)
    (hA : 0 ≤ A) :
    Side.Charged (bundle ψ M (target α C a F)) ψ (shell L t)
      (2 * gain α * √(A*π) * √(volume L) * t) := by
  have ha₀ := hh.trans_le ha
  have ht := ha₀.trans_le hat
  have hg := gain_pos α
  have haL := hl.trans (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _))
  intro S R hS hR
  refine (cost_le (W:=fun p _ => lift α C F p) hw.transverse ha₀ ha' hat haL
    hE (hn.mono hh ha) hψ hm hS hR ?_ (sqrt_nonneg (A*π)) ?_).trans ?_
  · intro p q i hr hi
    exact origin_shift hw (fun hn => hi (congrFun hn i)) (by rw [gap_zero];positivity) hr
  · intro H _ p _ _ c _
    rw [sq_sqrt (by positivity)]
    exact Track.fixed H p c _ (by positivity) (hw.bound hA p)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (fare_le ha₀ hat he) (by positivity)) (sqrt_nonneg _)) (sqrt_nonneg _)).trans_eq (by ring)

end Patchwork
end Moat
