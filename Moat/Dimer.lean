module

public import Moat.PutBounds

/-! # A uniform dimer variational bound
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace HC
variable {X : Type} [Fintype X]

variable {V : X → X → ℂ} {m : X → ℂ} {ψ : Wave X} {t a s : ℝ}

/-- Bootstrap the deviation from the prescribed monomer. -/
theorem dimer_deviation (hf : Fits .hard ψ) (hu : ‖ψ‖ = 1)
    (he : ∀ i, ann i ψ = m i • ψ + put (V i) ψ -
      create i ((2 * m i) • put (V i) ψ + put (V i) (put (V i) ψ)))
    (h0 : ∀ i, ∑ j, conj (V i j) * m j = 0)
    (ht : t ≤ 1/4) (hs : s ≤ 1/4) (htm : ∀ i, ‖m i‖ ≤ t)
    (hsv : ∀ i, size (V i) ≤ s) (hav : ∀ i, rms (V i) ≤ a) :
    ∀ i, ‖ann i ψ - m i • ψ‖ ≤ 4 * a := by
  intro i
  let r (j : X) := ‖ann j ψ - m j • ψ‖
  obtain ⟨j,_,hj⟩ := exists_max_image univ r ⟨i,mem_univ _⟩
  have hr : 0 ≤ r j := norm_nonneg _
  have hp : ‖put (V j) ψ‖ ≤ r j / 4 + a := by
    refine (centered_put hf hu (h0 j) (fun k => hj k (mem_univ _))).trans
      (add_le_add ?_ (hav j))
    exact (mul_le_mul_of_nonneg_right ((hsv j).trans hs) hr).trans_eq (by ring)
  have hd : r j ≤ 2 * ‖put (V j) ψ‖ := by
    dsimp only [r]
    rw [he j,show ∀ a b c : Wave X, a + b - c - a = b - c from fun _ _ _ => by abel]
    refine (norm_sub_le _ _).trans ((add_le_add le_rfl ((create_norm _ _).trans
      (norm_add_le _ _))).trans ?_)
    rw [norm_smul,norm_mul,Complex.norm_ofNat]
    have hn := norm_nonneg (put (V j) ψ)
    nlinarith [put_op (V j) (put (V j) ψ),htm j,hsv j,
      mul_le_mul_of_nonneg_right ((hsv j).trans hs) hn,
      mul_le_mul_of_nonneg_right ((htm j).trans ht) hn]
  exact (hj i (mem_univ _)).trans (by linarith)

theorem dimer_error (hf : Fits .hard ψ) (hu : ‖ψ‖ = 1)
    (he : ∀ i, ann i ψ = m i • ψ + put (V i) ψ -
      create i ((2 * m i) • put (V i) ψ + put (V i) (put (V i) ψ)))
    (h0 : ∀ i, ∑ j, conj (V i j) * m j = 0)
    (hs : s ≤ 1/4) (htm : ∀ i, ‖m i‖ ≤ t)
    (hsv : ∀ i, size (V i) ≤ s) (hav : ∀ i, rms (V i) ≤ a)
    (hR : ∀ i, ‖ann i ψ - m i • ψ‖ ≤ 4 * a) (i : X) :
    ‖ann i ψ - (m i • ψ + put (V i) ψ)‖ ≤ 4 * (t + s^2 + a) * a := by
  have ha := (rms_nonneg _).trans (hav i)
  have hs0 := (size_nonneg _).trans (hsv i)
  have ht0 := (norm_nonneg _).trans (htm i)
  have hp : size (V i) * (4*a) + rms (V i) ≤ 2*a := by
    linarith [mul_le_mul_of_nonneg_right ((hsv i).trans hs) ha,hav i]
  rw [he i,sub_right_comm,sub_self,zero_sub,norm_neg]
  refine (create_norm _ _).trans ((norm_add_le _ _).trans ?_)
  rw [norm_smul,norm_mul,Complex.norm_ofNat]
  have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (htm i) (show (0:ℝ) ≤ 2 by norm_num))
    ((centered_put hf hu (h0 i) hR).trans hp) (norm_nonneg _) (by positivity)
  have h2 := mul_le_mul (mul_le_mul_of_nonneg_left (hav i) (show (0:ℝ) ≤ 2 by norm_num))
    hp (add_nonneg (mul_nonneg (size_nonneg _) (by positivity)) (rms_nonneg _)) (by positivity)
  have h3 := mul_le_mul (hsv i) (mul_le_mul_of_nonneg_right (hsv i) (show 0 ≤ 4*a by positivity))
    (mul_nonneg (size_nonneg _) (by positivity)) hs0
  linarith [put_twice_coarse hf hu (h0 i) hR]

section Stencil
variable {L : ℕ} {E F : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

theorem stencil_map (A : E →ₗ[ℂ] F) (f : Site L → E) (x : Site L) :
    stencil (fun i => A (f i)) x = A (stencil f x) := by
  simp only [stencil,map_sub,map_smul,map_add]

theorem stencil_add (f g : Site L → E) (x : Site L) :
    stencil (fun i => f i + g i) x = stencil f x + stencil g x := by
  simp only [stencil,smul_add]; abel

theorem stencil_sub (f g : Site L → E) (x : Site L) :
    stencil (fun i => f i - g i) x = stencil f x - stencil g x := by
  simp only [stencil,smul_add,smul_sub]; abel

theorem stencil_vec (f : Site L → ℂ) (w : E) (x : Site L) :
    stencil (fun i => f i • w) x = stencil f x • w := by
  simp only [stencil,smul_eq_mul,smul_smul,add_smul,sub_smul,smul_add,mul_add]

theorem stencil_small {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {C : ℝ}
    (f : Site L → Y) (h : ∀ x, ‖f x‖ ≤ C) (x : Site L) : ‖stencil f x‖ ≤ 3*C := by
  unfold stencil
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,norm_div,norm_one,Complex.norm_ofNat]
  have hp := (norm_add_le (f (x+ex L) + f (x-ex L) + f (x+ey L)) (f (x-ey L))).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (h _) (h _))) (h _))) (h _))
  linarith [h x]

def putMap (ψ : Wave X) : (X → ℂ) →ₗ[ℂ] Wave X where
  toFun v := put v ψ
  map_add' _ _ := by simp [put_apply,add_smul,sum_add_distrib]
  map_smul' _ _ := by simp [put_apply,smul_sum,smul_smul]

theorem stencil_orth (V : Site L → X → ℂ) (m : X → ℂ)
    (h0 : ∀ i, ∑ j, conj (V i j) * m j = 0) (x : Site L) :
    ∑ j, conj (stencil V x j) * m j = 0 := by
  have he (i : Site L) : ∑ j, V i j * conj (m j) = 0 := by
    simpa using congrArg (conj : ℂ → ℂ) (h0 i)
  let p : (X → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun v => ∑ j, v j * conj (m j)
      map_add' := by intros; simp [add_mul,sum_add_distrib]
      map_smul' := by intros; simp [mul_sum,mul_assoc] }
  have hp : p (stencil V x) = 0 := by
    rw [←stencil_map]
    simp only [show ∀ i, p (V i) = 0 from he,stencil,add_zero,smul_zero,sub_zero]
  change ∑ j, stencil V x j * conj (m j) = 0 at hp
  simpa using congrArg (conj : ℂ → ℂ) hp

theorem density_of_deviation {m : Site L → ℂ} {ψ : Wave (Site L)} (hu : ‖ψ‖ = 1)
    (htm : ∀ i, ‖m i‖ = t) (hta : 8 * a ≤ t)
    (hR : ∀ i, ‖ann i ψ - m i • ψ‖ ≤ 4 * a) (i : Site L) :
    (t/2)^2 ≤ ‖ann i ψ‖ ^ 2 := by
  have hp := (norm_sub_norm_le (m i • ψ) (ann i ψ))
  rw [norm_smul,htm,hu,mul_one,norm_sub_rev] at hp
  have hi := (norm_nonneg _).trans (hR i)
  exact pow_le_pow_left₀ (by linarith) (by linarith [hR i]) _

variable [NeZero L]

theorem stencil_trial {m : Site L → ℂ} {V : Site L → Site L → ℂ}
    {ψ : Wave (Site L)} {C b d : ℝ} (h : Fits .hard ψ) (hu : ‖ψ‖ = 1)
    (hg : ∀ i, stencil m i = 0) (h0 : ∀ i, ∑ j, conj (V i j) * m j = 0)
    (hR : ∀ i, ‖ann i ψ - m i • ψ‖ ≤ 4 * a) (ha : 0 ≤ a)
    (hC : ∀ x, ‖stencil (fun i => ann i ψ - (m i • ψ + put (V i) ψ)) x‖ ≤ C)
    (hd : ∀ i, size (stencil V i) ≤ d) (hb : ∀ i, rms (stencil V i) ≤ b) (x : Site L) :
    ‖ga x ψ‖ ≤ d * (4*a) + b + C := by
  let g (i : Site L) := m i • ψ + put (V i) ψ
  let e (i : Site L) := ann i ψ - g i
  have he : ‖stencil e x‖ ≤ C := hC x
  have hp := centered_put h hu (stencil_orth V m h0 x) hR
  have hw := hp.trans (add_le_add (mul_le_mul_of_nonneg_right (hd x) (by positivity)) (hb x))
  have hh : stencil g x = put (stencil V x) ψ := by
    change stencil (fun i => m i • ψ + putMap ψ (V i)) x = _
    rw [stencil_add,stencil_vec,hg,zero_smul,zero_add,stencil_map]; rfl
  have heq : ga x ψ = put (stencil V x) ψ + stencil e x := by
    dsimp only [e]
    rw [stencil_sub,hh,ga_apply]; abel
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add hw he)

/-- Finite-volume criterion for an upper bound on the canonical bulk energy. -/
theorem dimer_upper (u : Repulsion) {n b d : ℝ} (hn : 0 < n) (hn' : n < 1)
    {m : Site L → ℂ} {V : Site L → Site L → ℂ}
    (h : ∀ i j, V i j = V j i) (hdiag : ∀ i, V i i = -(m i)^2)
    (hg : ∀ i, stencil m i = 0) (h0 : ∀ i, ∑ j, conj (V i j) * m j = 0)
    (ht : t ≤ 1/4) (hs : s ≤ 1/4) (htm : ∀ i, ‖m i‖ = t)
    (hta : 8 * a ≤ t) (hnt : n ≤ (t/2)^2)
    (hsv : ∀ i, size (V i) ≤ s) (hav : ∀ i, rms (V i) ≤ a)
    (hd : ∀ i, size (stencil V i) ≤ d) (hb : ∀ i, rms (stencil V i) ≤ b) :
    reduced u n ≤ (d * (4*a) + b + 3*(4 * (t + s^2 + a) * a))^2 + 100 / L := by
  obtain ⟨ψ,hf,hu,he⟩ := dimers m h hdiag
  have hr := dimer_deviation hf hu he h0 ht hs (fun i => (htm i).le) hsv hav
  have hc := dimer_error hf hu he h0 hs (fun i => (htm i).le) hsv hav hr
  have ha := (rms_nonneg _).trans (hav 0)
  refine trial_pointwise u hf hu hn hn'
    (fun i => hnt.trans (density_of_deviation hu htm hta hr i)) (fun i =>
      pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
  exact stencil_trial hf hu hg h0 hr ha (stencil_small _ hc) hd hb i

end Stencil

end HC
end Moat
