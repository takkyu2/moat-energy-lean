module

public import Moat.RecordCapture

/-! # Tests on momentum windows with the spare color left free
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


def P (ψ : Wave (Site L)) (T : Tag L) (f g : Site L → ℝ) :=
  bill (Spectral.atom ψ T) (rank f g)

def channel (f : Site L → ℝ) (x : Site L) :=
  Color.paint (Color.flat Bool) true (packet f x)

theorem channel_overlap (hf : ∀ k, f k * g k = 0) (x : Site L) :
    overlap (channel f x) (channel g x) = 0 := by
  rw [channel,channel,Color.flat_same,packet_overlap,sum_eq_zero,mul_zero]
  intro k _
  rcases mul_eq_zero.mp (hf k) with h|h <;> simp [h]

theorem channel_weight (f : Site L → ℝ) (x : Site L) :
    weight (channel f x) ≤ 2*area f/volume L := by
  have he := Color.flat_same (I:=Bool) true (packet f x) (packet f x)
  rw [overlap_self,overlap_self,Fintype.card_bool] at he
  have hv : weight (channel f x) = 2*weight (packet f x) := by
    exact_mod_cast he
  rw [hv,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (packet_weight _ _) (by norm_num)

theorem channel_mass (ψ : Wave (Site L)) (f : Site L → ℝ) :
    ∑ x, ‖lower (channel f x) (dyed ψ)‖^2 = Spectral.mass ψ f := by
  simp only [channel,dyed,Color.flat_erase,Color.split_norm (Color.flat_valid Bool _),packet_mass]

theorem P_eq (ψ : Wave (Site L)) (T : Tag L) (f g : Site L → ℝ) :
    P ψ T f g =
      ∑ x, (⟪T x (dyed ψ),lower (channel g x) (lower (channel f x) (dyed ψ))⟫_ℂ).re := by
  simp only [P,bill_rank,dyed,channel,Color.flat_erase]

def first (f g : Site L → ℝ) {a : ℝ} (ha : 0 < a) : Tag L :=
  fun x => witness (channel f x) (channel g x) ha

def second (f g : Site L → ℝ) {a : ℝ} (ha : 0 < a) (b : ℝ) : Tag L :=
  fun x => (b:ℂ)⁻¹ • move (channel f x) (channel g x) ha

theorem first_free (ho : ∀ k, f k * g k = 0) (ha : 0 < a)
    (hf : 2*area f ≤ a * volume L) : Solo (first f g ha) := by
  constructor
  · intro x φ
    have hh := (channel_weight f x).trans ((div_le_iff₀ (volume_pos L)).mpr hf)
    simpa only [first,Fintype.sum_unique,one_mul] using
      witness_bound (channel_overlap ho x) hh ha φ
  intro x _ _ u φ
  exact witness_free ha (Color.different _ (by decide : false ≠ true) _ _)
    (Color.different _ (by decide : false ≠ true) _ _) φ

theorem second_free (ho : ∀ k, f k * g k = 0) (ha : 0 < a)
    (hf : 2*area f ≤ a * volume L) (hb : 1 ≤ b)
    (hg : 2*area g ≤ b^2*a*volume L) : Solo (second f g ha b) := by
  have hp : 0 < b := by linarith
  constructor
  · intro x φ
    have hh := (channel_weight f x).trans ((div_le_iff₀ (volume_pos L)).mpr hf)
    have hm := (channel_weight g x).trans ((div_le_iff₀ (volume_pos L)).mpr hg)
    simp only [second,Fintype.sum_unique,one_mul,LinearMap.smul_apply,norm_smul,norm_inv,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,mul_pow,inv_pow]
    rw [inv_mul_le_iff₀ (by positivity)]
    exact move_bound (channel_overlap ho x) hh ha (one_le_pow₀ hb) hm φ
  intro x _ _ u φ
  simp only [second,LinearMap.smul_apply,map_smul]
  exact congrArg (_ • ·) (move_free ha (Color.different _ (by decide : false ≠ true) _ _)
    (Color.different _ (by decide : false ≠ true) _ _) φ)

theorem change_legs (ψ : Wave (Site L)) (f g : Site L → ℝ) (ha : 0 < a) (hb : 0 < b) :
    P ψ (first f g ha) g g = b * P ψ (second f g ha b) f g := by
  rw [P_eq,P_eq,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [first,exchange,second,LinearMap.smul_apply,inner_smul_left,map_inv₀,Complex.conj_ofReal,
    ←Complex.ofReal_inv,Complex.re_ofReal_mul,mul_inv_cancel_left₀ hb.ne']

theorem capture_pair (hu : ‖ψ‖ = 1) (ho : ∀ k, f k * g k = 0) (ha : 0 < a)
    (hf : 2*area f ≤ a * volume L) :
    Spectral.mass ψ f ≤ 2 * P ψ (first f g ha) f f + 12*a*volume L + 2*Spectral.mass ψ g := by
  have he := sum_le_sum (s:=univ) fun x _ => capture (channel_overlap ho x)
    ((channel_weight f x).trans ((div_le_iff₀ (volume_pos L)).mpr hf)) ha (dyed ψ)
  have hh : ‖dyed ψ‖ = 1 := (Color.split_norm (Color.flat_valid Bool _) ψ).trans hu
  simp only [hh,one_pow,mul_one,sum_add_distrib,←mul_sum,channel_mass,
    sum_const,nsmul_eq_mul,card_univ,card_site,Nat.cast_pow] at he
  rw [P_eq,volume]
  unfold first
  exact he.trans_eq (by ring)

theorem testers (hu : ‖ψ‖ = 1) (ho : ∀ k, f k * g k = 0) (ha : 0 < a)
    (hf : 2*area f ≤ a * volume L) (hb : 1 ≤ b)
    (hg : 2*area g ≤ b^2*a*volume L) :
    ∃ T U : Tag L, Solo T ∧ Solo U ∧
      Spectral.mass ψ f ≤ 2 * P ψ T f f + 12*a*volume L + 2*Spectral.mass ψ g ∧
      P ψ T g g = b * P ψ U f g :=
  ⟨_,_,first_free ho ha hf,second_free ho ha hf hb hg,
    capture_pair hu ho ha hf,change_legs _ _ _ _ (zero_lt_one.trans_le hb)⟩

end Record
end Moat
