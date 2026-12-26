module

public import Moat.Exponential

/-! # Monomer, dimer and trimer amplitudes acting on the hard-core vacuum
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset
open scoped ComplexConjugate InnerProductSpace

namespace HC
variable {X : Type} [Fintype X]

def put (v : X → ℂ) : Op X := ∑ x, v x • create x
def put₂ (V : X → X → ℂ) : Op X := ∑ x, create x * put (V x)
def put₃ (T : X → X → X → ℂ) : Op X := ∑ x, create x * put₂ (T x)

theorem put_apply (v : X → ℂ) (ψ : Wave X) :
    put v ψ = ∑ x, v x • create x ψ := by simp [put,LinearMap.sum_apply]

theorem put₂_apply (V : X → X → ℂ) (ψ : Wave X) :
    put₂ V ψ = ∑ x, create x (put (V x) ψ) := by simp [put₂,LinearMap.sum_apply]

theorem poly_put (v : X → ℂ) : Poly 1 (put v) := .sum fun x _ => .smul _ (.create x)
theorem poly_put₂ (V : X → X → ℂ) : Poly 2 (put₂ V) :=
  Poly.sum (f := fun x => create x * put (V x)) (fun x _ => .mul (.create x) (poly_put _))
theorem poly_put₃ (T : X → X → X → ℂ) : Poly 3 (put₃ T) :=
  Poly.sum (f := fun x => create x * put₂ (T x)) (fun x _ => .mul (.create x) (poly_put₂ _))

theorem diff_put (x : X) (v : X → ℂ) : Diff x (put v) (v x • (1 : Op X)) := by
  have h := Diff.sum (s := univ) (fun y _ => (Diff.create x y).smul (v y))
  simpa [put,smul_ite] using h

variable {V : X → X → ℂ} {T : X → X → X → ℂ}

theorem diff_put₂ (h : ∀ i j, V i j = V j i) (x : X) :
    Diff x (put₂ V) ((2 : ℂ) • put (V x)) := by
  have hh := Diff.sum (s := univ) (fun y _ =>
    (Diff.create x y).mul (diff_put x (V y)) (.create y))
  simp only [ite_mul,one_mul,zero_mul,mul_smul_comm,mul_one,sum_add_distrib,
    sum_ite_eq,mem_univ,ite_true] at hh
  simp_rw [show ∀ y, V y x = V x y from fun y => h y x] at hh
  rw [two_smul]
  exact hh

theorem diff_put₃ (h₁ : ∀ i j, T i j = T j i) (h₂ : ∀ i j k, T i j k = T i k j)
    (x : X) : Diff x (put₃ T) ((3 : ℂ) • put₂ (T x)) := by
  have hh := Diff.sum (s := univ) (fun y _ =>
    (Diff.create x y).mul (diff_put₂ (h₂ y) x) (.create y))
  simp only [ite_mul,one_mul,zero_mul,mul_smul_comm,sum_add_distrib,
    sum_ite_eq,mem_univ,ite_true,←smul_sum] at hh
  simp_rw [show ∀ y, T y x = T x y from fun y => h₁ y x] at hh
  rw [show (3 : ℂ) = 1 + 2 by norm_num,add_smul,one_smul]
  exact hh

def cluster (m : X → ℂ) (V : X → X → ℂ) (T : X → X → X → ℂ) : Op X :=
  put m + (1/2 : ℂ) • put₂ V + (1/6 : ℂ) • put₃ T

def field (V : X → X → ℂ) (T : X → X → X → ℂ) (x : X) : Op X :=
  put (V x) + (1/2 : ℂ) • put₂ (T x)

def deriv (m : X → ℂ) (V : X → X → ℂ) (T : X → X → X → ℂ) (x : X) : Op X :=
  m x • (1 : Op X) + field V T x

theorem poly_cluster (m : X → ℂ) (V : X → X → ℂ) (T : X → X → X → ℂ) :
    Poly 1 (cluster m V T) :=
  .add (.add (poly_put _) (.smul _ ((poly_put₂ _).weaken (by decide))))
    (.smul _ ((poly_put₃ _).weaken (by decide)))

theorem poly_deriv (m : X → ℂ) (V : X → X → ℂ) (T : X → X → X → ℂ) (x : X) :
    Poly 0 (deriv m V T x) :=
  .add (.smul _ .one) (.add ((poly_put _).weaken (by decide))
    (.smul _ ((poly_put₂ _).weaken (by decide))))

theorem diff_cluster (m : X → ℂ) (h : ∀ i j, V i j = V j i)
    (h₁ : ∀ i j, T i j = T j i) (h₂ : ∀ i j k, T i j k = T i k j) (x : X) :
    Diff x (cluster m V T) (deriv m V T x) := by
  have hx := ((diff_put x m).add ((diff_put₂ h x).smul (1/2 : ℂ))).add
    ((diff_put₃ h₁ h₂ x).smul (1/6 : ℂ))
  rw [smul_smul,smul_smul,show (1/2 : ℂ) * 2 = 1 by norm_num,
    show (1/6 : ℂ) * 3 = 1/2 by norm_num,one_smul,add_assoc (m x • (1 : Op X))] at hx
  exact hx

theorem diff_deriv (m : X → ℂ) (V : X → X → ℂ)
    (h₂ : ∀ i j k, T i j k = T i k j) (x : X) :
    Diff x (deriv m V T x) (V x x • (1 : Op X) + put (T x x)) := by
  have hx := ((Diff.one x).smul (m x)).add
    ((diff_put x (V x)).add ((diff_put₂ (h₂ x) x).smul (1/2 : ℂ)))
  rw [smul_zero,zero_add,smul_smul,show (1/2 : ℂ) * 2 = 1 by norm_num,one_smul] at hx
  exact hx

/-- An actual hard-core state with the prescribed connected coefficients.
No smallness, decay or definiteness requirement on the kernels. -/
theorem clusters (m : X → ℂ) (h : ∀ i j, V i j = V j i)
    (h₁ : ∀ i j, T i j = T j i) (h₂ : ∀ i j k, T i j k = T i k j)
    (hd : ∀ i, V i i = -(m i)^2) :
    ∃ ψ : Wave X, Fits .hard ψ ∧ ‖ψ‖ = 1 ∧ ∀ i,
      ann i ψ = m i • ψ + field V T i ψ -
        create i (put (T i i) ψ + (2 * m i) • field V T i ψ + field V T i (field V T i ψ)) := by
  have ha := poly_cluster m V T
  refine ⟨_,(exp_state ha).1,(exp_state ha).2,fun i => ?_⟩
  rw [exp_exact ha (poly_deriv m V T i) (diff_cluster m h h₁ h₂ i) (diff_deriv m V h₂ i)]
  simp only [deriv,LinearMap.add_apply,LinearMap.smul_apply,one_apply_eq_self,
    hd,map_add,map_smul,smul_add,smul_smul]
  module

theorem dimers (m : X → ℂ) (h : ∀ i j, V i j = V j i) (hd : ∀ i, V i i = -(m i)^2) :
    ∃ ψ : Wave X, Fits .hard ψ ∧ ‖ψ‖ = 1 ∧ ∀ i,
      ann i ψ = m i • ψ + put (V i) ψ -
        create i ((2 * m i) • put (V i) ψ + put (V i) (put (V i) ψ)) := by
  obtain ⟨ψ,hf,hu,he⟩ := clusters (T := fun _ _ _ => 0) m h
    (by intros; rfl) (by intros; rfl) hd
  have hz : put (fun _ : X => 0) = 0 := by simp [put]
  have hz' : put₂ (fun _ _ : X => 0) = 0 := by simp [put₂,hz]
  exact ⟨ψ,hf,hu,by simpa only [field,hz,hz',smul_zero,add_zero,LinearMap.zero_apply,zero_add] using he⟩

end HC
end Moat
