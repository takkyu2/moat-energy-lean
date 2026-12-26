module

public import Moat.Fourier
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! # An explicit two-parameter family of finite momentum strips
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace HC
variable {L M K : ℕ} [NeZero L]

/-- First-coordinate labels of a fixed arc segment. -/
theorem arc_angle (h : L = 64 * M * K) {i : ℕ} (hi : i < M*K) :
    0 ≤ angle (i : ZMod L) ∧ angle (i : ZMod L) ≤ 1/8 := by
  have hii : i < L := by rw [h,mul_assoc]; omega
  have hL : 0 < (L : ℝ) := by exact_mod_cast NeZero.pos L
  have h8 : 64 * (i : ℝ) ≤ L := by
    exact_mod_cast (show 64*i ≤ L by rw [h,mul_assoc]; omega)
  rw [angle,ZMod.val_natCast_of_lt hii]
  constructor
  · positivity
  rw [←mul_div_assoc,div_le_iff₀ hL]
  nlinarith [mul_le_mul_of_nonneg_right pi_le_four (Nat.cast_nonneg (α := ℝ) i)]

theorem cos_close_one {x : ℝ} (h : 0 ≤ x) : 1-x ≤ cos x := by
  have hi := (abs_le.mp (abs_cos_sub_cos_le x 0)).1
  rw [sub_zero,abs_of_nonneg h,cos_zero] at hi
  linarith

/-- K successive y labels approximating a prescribed angle. -/
theorem rounded_y (h : L = 64 * M * K) (hM : 0 < M) (hK : 0 < K)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ π) :
    ∃ base : ℕ, ∀ j : ℕ, j < K →
      base + j < L ∧ |angle ((base + j : ℕ) : ZMod L) - θ| ≤ 1/M := by
  let q := θ * L / (2 * π)
  let base := ⌊q⌋₊
  have hL : 0 < (L : ℝ) := by exact_mod_cast NeZero.pos L
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hu : q ≤ (L : ℝ) / 2 := by
    dsimp only [q]
    rw [div_le_iff₀ (by positivity : 0 < 2*π)]
    nlinarith
  have hb : (base : ℝ) ≤ q := Nat.floor_le hq
  have hb' : q < base + (1 : ℝ) := Nat.lt_floor_add_one q
  have h2 : 2*base ≤ L := by exact_mod_cast (show 2*(base : ℝ) ≤ L by linarith)
  have hl : 2*K ≤ L := by rw [h]; exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨base,fun j hj => ?_⟩
  have hij : base + j < L := by omega
  have hk : (j : ℝ) < K := by exact_mod_cast hj
  have hk' : 1 ≤ (K : ℝ) := by exact_mod_cast hK
  have hh : |(base : ℝ) + j - q| ≤ K := abs_le.mpr ⟨by linarith,by linarith⟩
  refine ⟨hij,?_⟩
  rw [angle,ZMod.val_natCast_of_lt hij,Nat.cast_add]
  have he : 2*π*(((base : ℝ) + j)/L)-θ = (2*π/L)*((base : ℝ)+j-q) := by
    dsimp [q]; field_simp
  rw [he,abs_mul,abs_of_pos (by positivity : 0 < 2*π/L)]
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*π/L)).trans ?_
  rw [div_mul_eq_mul_div,div_le_div_iff₀ hL hM']
  rw [h,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  have hmk := mul_nonneg (Nat.cast_nonneg (α := ℝ) K) (Nat.cast_nonneg (α := ℝ) M)
  linarith [mul_le_mul_of_nonneg_right pi_le_four hmk]

omit [NeZero L] in
theorem rectangle {H : ℕ} (hH : H ≤ L) (P : Site L → Prop)
    (hr : ∀ i < H, ∃ b : ℕ, ∀ j < K, b + j < L ∧
      P ((i : ZMod L),((b+j : ℕ) : ZMod L))) :
    ∃ S : Finset (Site L), S.card = H*K ∧ ∀ k ∈ S, P k := by
  choose b hb using fun i : Fin H => hr i i.isLt
  let f (p : Fin H × Fin K) : Site L := (p.1.val,((b p.1+p.2.val : ℕ) : ZMod L))
  have hf : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨k,l⟩ e
    obtain ⟨ex,ey⟩ := Prod.ext_iff.mp e
    have ex' := congrArg ZMod.val ex
    have ey' := congrArg ZMod.val ey
    dsimp [f] at ex' ey'
    rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le i.isLt hH),
      ZMod.val_natCast_of_lt (lt_of_lt_of_le k.isLt hH)] at ex'
    rw [ZMod.val_natCast_of_lt (hb i j j.isLt).1,
      ZMod.val_natCast_of_lt (hb k l l.isLt).1] at ey'
    have hi : i = k := Fin.ext ex'
    subst k
    exact Prod.ext rfl (Fin.ext (Nat.add_left_cancel ey'))
  refine ⟨univ.image f,by simp [card_image_of_injective _ hf],?_⟩
  intro k hk
  obtain ⟨p,_,rfl⟩ := mem_image.mp hk
  exact (hb _ _ p.2.isLt).2

theorem moat_strip (h : L = 64 * M * K) (hM : 0 < M) (hK : 0 < K) :
    ∃ S : Finset (Site L), S.card = M*K*K ∧ ∀ k ∈ S,
      7/8 ≤ (phase k (ex L)).re ∧ |g (momentum k)| ≤ 1/M := by
  refine rectangle (by rw [h,mul_assoc]; omega) _ ?_
  intro i hi
  have ⟨hi₀,hi₁⟩ := arc_angle h hi
  let a := cos (angle (i : ZMod L))
  have ha : 7/8 ≤ a := by
    dsimp [a]; linarith [cos_close_one hi₀]
  have ha' : a ≤ 1 := cos_le_one _
  obtain ⟨b,hb⟩ := rounded_y h hM hK (arccos_nonneg (1-a)) (arccos_le_pi _)
  refine ⟨b,fun j hj => ⟨(hb j hj).1,?_⟩⟩
  rw [(phase_step _).1]
  refine ⟨ha,?_⟩
  have hh := (abs_cos_sub_cos_le _ _).trans (hb j hj).2
  rw [cos_arccos (by linarith : -1 ≤ 1-a) (by linarith)] at hh
  change |a + cos _ - 1| ≤ _
  rw [show ∀ (b : ℝ), a+b-1 = b-(1-a) from fun _ => by ring]
  exact hh

def Step (d : Site L) := d = ex L ∨ d = -ex L ∨ d = ey L ∨ d = -ey L

theorem phase_lipschitz (x : ZMod L) : ‖ZMod.stdAddChar x - 1‖ ≤ angle x := by
  rw [ZMod.stdAddChar_apply,ZMod.toCircle_eq_circleExp,Circle.coe_exp,mul_comm]
  have hn : 0 ≤ angle x := by unfold angle; positivity
  exact (norm_exp_I_mul_ofReal_sub_one_le (x := angle x)).trans_eq
    (by rw [Real.norm_eq_abs,abs_of_nonneg hn])

theorem small_angle (h : L = 64 * M * K) (hM : 0 < M) {i : ℕ} (hi : i < K) :
    angle (i : ZMod L) ≤ 1/M := by
  have h8 : 8 * i * M ≤ L := by
    rw [h,mul_right_comm (8:ℕ) i M]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) hi.le
  have hil : i < L := lt_of_lt_of_le hi (by rw [h]; exact Nat.le_mul_of_pos_left _ (by positivity))
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  have hl : 0 < (L : ℝ) := by exact_mod_cast NeZero.pos L
  rw [angle,ZMod.val_natCast_of_lt hil,←mul_div_assoc,div_le_div_iff₀ hl hm]
  have h8' : 8 * (i : ℝ) * M ≤ L := by exact_mod_cast h8
  linarith [mul_le_mul_of_nonneg_right pi_le_four
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hm.le)]

theorem low_patch (h : L = 64 * M * K) (hM : 0 < M) :
    ∃ S : Finset (Site L), S.card = K*K ∧ ∀ k ∈ S,
      7/8 ≤ (phase k (ex L)).re ∧ ∀ d, Step d → ‖phase k d - 1‖ ≤ 1/M := by
  have hkl : K ≤ L := by rw [h]; exact Nat.le_mul_of_pos_left _ (by positivity)
  refine rectangle hkl _ (fun i hi => ⟨0,fun j hj => ?_⟩)
  rw [zero_add]
  refine ⟨hj.trans_le hkl,?_,?_⟩
  · rw [(phase_step _).1]
    have ⟨hx,hx'⟩ := arc_angle h (hi.trans_le (Nat.le_mul_of_pos_left K hM))
    exact le_trans (by linarith : (7:ℝ)/8 ≤ 1 - angle (i : ZMod L)) (cos_close_one hx)
  · let k : Site L := (i,j)
    have hx : ‖phase k (ex L) - 1‖ ≤ 1/M := by
      simpa [phase,k,ex] using (phase_lipschitz _).trans (small_angle h hM hi)
    have hy : ‖phase k (ey L) - 1‖ ≤ 1/M := by
      simpa [phase,k,ey] using (phase_lipschitz _).trans (small_angle h hM hj)
    have he (d : Site L) : ‖phase k (-d)-1‖ = ‖phase k d-1‖ := by
      rw [phase_neg,show conj (phase k d) - 1 = conj (phase k d - 1) by rw [map_sub,map_one],
        Complex.norm_conj]
    change ∀ d, Step d → ‖phase k d - 1‖ ≤ 1/M
    rintro d (rfl|rfl|rfl|rfl)
    · exact hx
    · rwa [he]
    · exact hy
    · rwa [he]

end HC
end Moat
