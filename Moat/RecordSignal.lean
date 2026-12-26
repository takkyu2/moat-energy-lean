module

public import Moat.RecordPair
public import Moat.Annular

/-! # Bilinear decomposition of the shell identity around two nested axis cutoffs
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Record
open Moat.Spectral Moat.Dual

variable {L : ℕ} [NeZero L] {ψ : Wave (Site L)} {N : ℕ} {T U : Tag L}
    {f g c m : Site L → ℝ} {a b d h t r : ℝ}


theorem P_swap (ψ : Wave (Site L)) (T : Tag L) (f g : Site L → ℝ) :
    P ψ T f g = P ψ T g f := by
  rw [P_eq,P_eq]
  exact sum_congr rfl fun x _ => by rw [lower_comm]

theorem P_bound (hu : ‖ψ‖ = 1) (hs : Solo T) (f g : Site L → ℝ) :
    |P ψ T f g| ≤ √(Spectral.mass ψ f * (2*area g + Spectral.mass ψ g)) := by
  have hm := Spectral.mass_nonneg ψ f
  have hm' := Spectral.mass_nonneg ψ g
  have ha := area_nonneg g
  apply le_of_sq_le_sq _ (sqrt_nonneg _)
  rw [sq_abs,sq_sqrt (by positivity)]
  exact hs.rank_le hu f g

theorem P_add (ψ : Wave (Site L)) (T : Tag L) (f g c : Site L → ℝ) :
    P ψ T (f+g) c = P ψ T f c + P ψ T g c := by
  simp only [P,bill,rank,Pi.add_apply,add_mul,sum_add_distrib]

theorem P_sub (ψ : Wave (Site L)) (T : Tag L) (f g c : Site L → ℝ) :
    P ψ T (f-g) c = P ψ T f c - P ψ T g c := by
  simp only [P,bill,rank,Pi.sub_apply,sub_mul,sum_sub_distrib]

theorem P_add_right (ψ : Wave (Site L)) (T : Tag L) (f g c : Site L → ℝ) :
    P ψ T f (g+c) = P ψ T f g + P ψ T f c := by
  simp only [P,bill,rank,Pi.add_apply,mul_add,add_mul,sum_add_distrib]

theorem P_scale (ψ : Wave (Site L)) (T : Tag L) (a b : ℝ) (f g : Site L → ℝ) :
    P ψ T (a • f) (b • g) = a*b*P ψ T f g := by
  simp only [P,bill,rank,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem area_scale (a : ℝ) (m : Site L → ℝ) : area (a • m) = a^2*area m := by
  simp only [area,Pi.smul_apply,smul_eq_mul,mul_pow,←mul_sum]

theorem mass_scale (ψ : Wave (Site L)) (a : ℝ) (m : Site L → ℝ) :
    Spectral.mass ψ (a • m) = a^2*Spectral.mass ψ m := by
  simp only [Spectral.mass,Pi.smul_apply,smul_eq_mul,mul_pow,mul_assoc,←mul_sum]

theorem testers_scaled (hu : ‖ψ‖ = 1) (ho : ∀ k, c k * m k = 0) (ha : 0 < a)
    (hf : 2*area c ≤ a * volume L) (hb : 1 ≤ b)
    (hg : area m ≤ 32*b^2*a*volume L) :
    ∃ T U : Tag L, Solo T ∧ Solo U ∧
      Spectral.mass ψ c ≤ 2 * P ψ T c c + 12*a*volume L + Spectral.mass ψ m/32 ∧
      P ψ T m m = 8*b*P ψ U c m := by
  have he : ∀ k, c k * ((1/8:ℝ) • m) k = 0 := by
    intro k
    rw [Pi.smul_apply,smul_eq_mul,mul_left_comm,ho,mul_zero]
  obtain ⟨T,U,ht,hu',hc,hh⟩ := testers hu he ha hf hb (by rw [area_scale];linarith only [hg])
  refine ⟨T,U,ht,hu',?_,?_⟩
  · rw [mass_scale] at hc
    linarith only [hc]
  rw [P_scale,show P ψ U c ((1/8:ℝ) • m) = 1*(1/8)*P ψ U c m by
    simpa only [one_smul] using P_scale ψ U 1 (1/8) c m] at hh
  linarith only [hh]

theorem decompose (ψ : Wave (Site L)) (T : Tag L) (c f g m : Site L → ℝ) :
    P ψ T (f+m) (f+m) = P ψ T c c + P ψ T (f-c) (f+c) +
      2*P ψ T (m-g) f + 2*P ψ T f g + P ψ T m m := by
  simp only [P_add,P_add_right,P_sub]
  rw [P_swap ψ T c f,P_swap ψ T m f,P_swap ψ T g f]
  ring

def radial (L : ℕ) [NeZero L] (t : ℝ) := cut (shell L t) (fun _ => 1)

theorem P_shell (hψ : State .hard N ψ) (hs : Solo T)
    (ht : 0 < t) (ht' : t ≤ 3) (hL : 1 ≤ t*L) (hn : (N:ℝ) ≤ t*volume L) :
    |P ψ T (radial L t) (radial L t)| ≤ 36*cost ψ t := by
  let one : Unit → Site L → ℝ := fun _ _ => 1
  have ho : Overlap one 1 := by
    constructor
    · intro i k; simp [one]
    intro k; simp [one]
  have hp : Priced (Spectral.atom ψ T) ψ N univ 1 := by
    have he : model ψ (fun x (_ _ : Unit) => T x) one one = Spectral.atom ψ T := by
      funext k q
      simp only [model,Fintype.sum_unique,one,rank,one_mul]
    rw [←he]
    exact model_price hψ hs ho ho (by norm_num) univ
  have hk : Spectral.Symmetric (Spectral.atom ψ T) := atom_comm ψ T
  have he := hp.telescope hk zero_le_one ht hL hn ht' (subset_univ _)
  have hz : rect (Spectral.atom ψ T) univ univ = 0 := by
    simpa only [bill,one_mul,rect] using kill_bill hψ.fits T (fun _ => 1)
  rw [level,level,shell_full L le_rfl,hz,zero_sub,abs_neg,mul_one] at he
  unfold P radial
  rw [←rect_bill]
  simpa only [rank,one_mul] using he

theorem reduction (hψ : State .hard N ψ) (ho : ∀ k, c k * m k = 0) (ha : 0 < a)
    (hf : 2*area c ≤ a * volume L) (hb : 1 ≤ b) (hg : area m ≤ 32*b^2*a*volume L)
    (ht : 0 < t) (ht' : t ≤ 3) (hL : 1 ≤ t*L) (hn : (N:ℝ) ≤ t*volume L)
    (hs : f+m = radial L t) (g : Site L → ℝ) :
    ∃ T U : Tag L, Solo T ∧ Solo U ∧
      Spectral.mass ψ c ≤ 72*cost ψ t + 12*a*volume L + Spectral.mass ψ m/32 +
        2*√(Spectral.mass ψ (f-c) * (2*area (f+c)+Spectral.mass ψ (f+c))) +
        4*√(Spectral.mass ψ (m-g) * (2*area f+Spectral.mass ψ f)) +
        4*|P ψ T f g| + 16*b*|P ψ U c m| := by
  obtain ⟨T,U,hT,hU,hc,he⟩ := testers_scaled hψ.unit ho ha hf hb hg
  refine ⟨T,U,hT,hU,?_⟩
  have hw := decompose ψ T c f g m
  rw [hs,he] at hw
  linarith only [hw,hc,(abs_le.mp (P_shell hψ hT ht ht' hL hn)).2,
    (abs_le.mp (P_bound hψ.unit hT (f-c) (f+c))).1,
    (abs_le.mp (P_bound hψ.unit hT (m-g) f)).1,
    neg_le_abs (P ψ T f g),mul_le_mul_of_nonneg_left
      (neg_le_abs (P ψ U c m)) (zero_le_one.trans hb)]

end Record
end Moat
