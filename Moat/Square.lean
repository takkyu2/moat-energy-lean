module

public import Moat.Envelope

/-! # Autocorrelation of a lattice square and its first differences
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace HC
variable {L M K : ℕ} [NeZero L]

variable {r : ℕ}

def square (L r : ℕ) : Finset (Site L) :=
  (range r ×ˢ range r).image (fun p => ((p.1 : ZMod L),(p.2 : ZMod L)))

def window (r : ℕ) (x : Site L) : ℂ := if x ∈ square L r then 1 else 0

def shared (r : ℕ) (x : Site L) := ∑ y ∈ square L r, window r (x+y)

omit [NeZero L] in
theorem square_sum {Y : Type} [AddCommMonoid Y] (hr : r ≤ L) (f : Site L → Y) :
    ∑ x ∈ square L r, f x = ∑ i ∈ range r, ∑ j ∈ range r, f ((i : ZMod L),(j : ZMod L)) := by
  have hin : Set.InjOn (fun p : ℕ × ℕ => ((p.1 : ZMod L),(p.2 : ZMod L)))
      (↑(range r ×ˢ range r) : Set (ℕ × ℕ)) := by
    intro p hp q hq he
    simp only [mem_coe,mem_product,mem_range] at hp hq
    have he' := congrArg (fun x : Site L => (x.1.val,x.2.val)) he
    simpa only [ZMod.val_natCast_of_lt (hp.1.trans_le hr),ZMod.val_natCast_of_lt (hp.2.trans_le hr),
      ZMod.val_natCast_of_lt (hq.1.trans_le hr),ZMod.val_natCast_of_lt (hq.2.trans_le hr),
      Prod.mk.eta] using he'
  rw [square,sum_image hin,sum_product]

omit [NeZero L] in
theorem square_card (hr : r ≤ L) : (square L r).card = r^2 := by
  simpa [sq] using square_sum hr (fun _ => (1:ℕ))

omit [NeZero L] in
theorem window_norm (r : ℕ) (x : Site L) : ‖window r x‖ ≤ 1 := by
  unfold window; split <;> simp

theorem window_sum (hr : r ≤ L) (d : Site L) :
    ∑ x, ‖window r (x+d)‖ = (r : ℝ)^2 := by
  have he := Equiv.sum_comp (Equiv.addRight d) (fun x => ‖window r x‖)
  refine he.trans ?_
  simp [window,apply_ite norm,square_card hr]

omit [NeZero L] in
theorem shared_zero (hr : r ≤ L) : shared r (0 : Site L) = (r : ℂ)^2 := by
  unfold shared
  rw [sum_congr rfl (g := fun _ => (1:ℂ)) (fun x hx => by simp [window,hx]),
    sum_const,square_card hr]
  simp

omit [NeZero L] in
theorem shared_even (r : ℕ) (x : Site L) : shared r (-x) = shared r x := by
  have hh (d : Site L) : shared r d =
      ∑ y ∈ square L r, ∑ z ∈ square L r, if z = d+y then (1:ℂ) else 0 := by
    simp [shared,window]
  rw [hh,hh,sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  simp only [show y = -x+z ↔ z = x+y from by constructor <;> intro h <;> rw [h] <;> abel]

theorem shared_size (hr : r ≤ L) : size (fun x : Site L => shared r x) ≤ (r : ℝ)^4 := by
  unfold size shared
  refine (sum_le_sum fun x _ => norm_sum_le _ _).trans ?_
  rw [sum_comm]
  simp_rw [window_sum hr]
  rw [sum_const,square_card hr,nsmul_eq_mul,Nat.cast_pow]
  exact le_of_eq (by ring)

omit [NeZero L] in
theorem shared_diff (hr : r ≤ L) {d : Site L} (hd : d = ex L ∨ d = ey L) :
    ∃ (a b : ℕ → Site L), ∀ x, delta d (shared r) x =
      ∑ i ∈ range r, (window r (x + a i) - window r (x + b i)) := by
  rcases hd with rfl|rfl
  · refine ⟨fun j => (r,j),fun j => (0,j),fun x => ?_⟩
    unfold delta shared
    rw [square_sum hr,square_sum hr,sum_comm,sum_comm (f := fun i j : ℕ =>
      window r (x+((i : ZMod L),(j : ZMod L)))),←sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [←sum_sub_distrib]
    have he (i : ℕ) : x + ex L + ((i:ZMod L),(j:ZMod L)) =
        x + (((i+1 : ℕ) : ZMod L),(j:ZMod L)) := by
      ext <;> simp [ex,add_assoc,add_comm (1:ZMod L)]
    simp_rw [he]
    simpa only [Nat.cast_zero] using
      sum_range_sub (fun i : ℕ => window r (x + ((i : ZMod L),(j : ZMod L)))) r
  · refine ⟨fun i => (i,r),fun i => (i,0),fun x => ?_⟩
    unfold delta shared
    rw [square_sum hr,square_sum hr,←sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [←sum_sub_distrib]
    have he (j : ℕ) : x + ey L + ((i:ZMod L),(j:ZMod L)) =
        x + ((i:ZMod L),((j+1 : ℕ) : ZMod L)) := by
      ext <;> simp [ey,add_assoc,add_comm (1:ZMod L)]
    simp_rw [he]
    simpa only [Nat.cast_zero] using
      sum_range_sub (fun j : ℕ => window r (x + ((i : ZMod L),(j : ZMod L)))) r

theorem shared_positive_step (hr : r ≤ L) {d : Site L} (hd : d = ex L ∨ d = ey L) :
    (∀ x, ‖delta d (shared r) x‖ ≤ 2*r) ∧ size (delta d (shared r)) ≤ 2*r^3 := by
  obtain ⟨a,b,he⟩ := shared_diff hr hd
  have hb (x : Site L) : ‖delta d (shared r) x‖ ≤
      ∑ i ∈ range r, (‖window r (x+a i)‖ + ‖window r (x+b i)‖) := by
    rw [he]
    exact (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sub_le _ _)
  constructor
  · intro x
    refine (hb x).trans ((sum_le_sum fun i _ =>
      add_le_add (window_norm _ _) (window_norm _ _)).trans ?_)
    rw [sum_const,card_range,nsmul_eq_mul]
    exact le_of_eq (by ring)
  · refine (sum_le_sum (fun x _ => hb x)).trans ?_
    rw [sum_comm]
    simp_rw [sum_add_distrib,window_sum hr]
    simp [nsmul_eq_mul]
    exact le_of_eq (by ring)

theorem shared_step (hr : r ≤ L) {d : Site L} (hd : Step d) :
    (∀ x, ‖delta d (shared r) x‖ ≤ 2*r) ∧ size (delta d (shared r)) ≤ 2*r^3 := by
  have hn (e : Site L) (he : e = ex L ∨ e = ey L) :
      (∀ x, ‖delta (-e) (shared r) x‖ ≤ 2*r) ∧ size (delta (-e) (shared r)) ≤ 2*r^3 := by
    have hh := shared_positive_step hr he
    have heq : delta (-e) (shared r) = fun x => delta e (shared r) (-x) := by
      funext x
      rw [delta,delta,shared_even,show -x+e = -(x+ -e) by abel,shared_even]
    rw [heq]
    exact ⟨fun x => hh.1 (-x), (size_equiv _ (Equiv.neg _)).trans_le hh.2⟩
  rcases hd with rfl|rfl|rfl|rfl
  · exact shared_positive_step hr (.inl rfl)
  · exact hn _ (.inl rfl)
  · exact shared_positive_step hr (.inr rfl)
  · exact hn _ (.inr rfl)

def tent (r : ℕ) : Site L → ℂ := ((r : ℂ)^2)⁻¹ • shared r

omit [NeZero L] in
theorem tent_zero (hr : r ≤ L) (hp : 0 < r) : tent r (0 : Site L) = 1 := by
  rw [tent,Pi.smul_apply,smul_eq_mul,shared_zero hr,inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne'))]

omit [NeZero L] in
theorem tent_even (r : ℕ) (x : Site L) : tent r (-x) = tent r x := by
  simp [tent,shared_even]

theorem tent_size (hr : r ≤ L) (hp : 0 < r) : size (tent (L := L) r) ≤ (r : ℝ)^2 := by
  rw [tent,size_smul,norm_inv,norm_pow,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (shared_size hr) (by positivity :
    0 ≤ ((r : ℝ)^2)⁻¹)).trans_eq ?_
  field_simp

theorem tent_step (hr : r ≤ L) (hp : 0 < r) {d : Site L} (hd : Step d) :
    (∀ x, ‖delta d (tent r) x‖ ≤ 2/r) ∧ size (delta d (tent r)) ≤ 2*r := by
  have he : delta d (tent r) = ((r : ℂ)^2)⁻¹ • delta d (shared r) := by
    funext x; simp [delta,tent,mul_sub]
  have hh := shared_step hr hd
  rw [he,size_smul,norm_inv,norm_pow,Complex.norm_natCast]
  constructor
  · intro x
    rw [Pi.smul_apply,norm_smul,norm_inv,norm_pow,Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left (hh.1 x) (by positivity :
      0 ≤ ((r : ℝ)^2)⁻¹)).trans_eq ?_
    field_simp
  · refine (mul_le_mul_of_nonneg_left hh.2 (by positivity :
      0 ≤ ((r : ℝ)^2)⁻¹)).trans_eq ?_
    field_simp

end HC
end Moat
