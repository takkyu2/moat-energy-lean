module

public import Moat.CutbackShell

/-! # The two different sharp cutoffs in the physical three-annihilator expression
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Cutback
open Moat.Chords Moat.Patchwork
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}
open Moat.Spectral Moat.Dual Moat.Localized Moat.Cloud
variable {I : Type} [Fintype I] {P Q X Y E h D : ℝ} {z : Site L}
    {f : I → Site L → ℝ} {g : J → Site L → ℝ}
    {N : ℕ} {σ : Repulsion} {ψ : Wave (Site L)} {S R : Finset (Site L)}
variable {a b R₁ R₂ : ℝ} {M : Family L I J}
open Moat.Mirror Moat.Receiver
variable {U : Type} [Fintype U] [Nonempty U] {G : ℝ}
    {V : Site L → Bool × I → Op U (Site L)} {F : Bool → J → Site L → ℝ}
    {u : Bool → I → Site L → ℝ} {w : Bool → J → Site L → ℝ}

def restrict (t : ℝ) (u : Bool → I → Site L → ℝ) (o : Bool) (i : I) :=
  cut (shell L t) (u o i)

def samples (r G : ℝ) (j : U) (F : Bool → J → Site L → ℝ)
    (V : Site L → Bool × I → Op U (Site L)) :=
  Patchwork.block (Fringe.pack r G (flat (Relay.privateList r j (byAxis I F) V)))

theorem value (hr : 1 < r) (G a b : ℝ) (j : U) (F : Bool → J → Site L → ℝ)
    (V : Site L → Bool × I → Op U (Site L)) (u : Bool → I → Site L → ℝ)
    (w : Bool → J → Site L → ℝ) (ψ : Wave (Site L)) :
    (√G)⁻¹*Receiver.line r F V (restrict a u) (restrict b w) ψ =
      ∑ o, rect (Spectral.model ψ (samples r G j F V o) (u o) (w o))
        (shell L a) (shell L b) := by
  simp only [Receiver.line,restrict,model_rect,tracePair,bill_rank,samples,Patchwork.block,Fringe.pack,flat,
    dyed,compress_inner,LinearMap.smul_apply,Relay.privateList,byAxis,LinearMap.comp_apply,
    inner_smul_left,Complex.conj_ofReal,Complex.re_ofReal_mul,raise_adj,private_lower hr,mul_sum]

omit [Fintype I] in
theorem restrict_eq (hu : ∀ o, Receiver.inside d (u o)) : restrict d u = u := by
  funext o i k
  by_cases hk : k ∈ shell L d
  · exact ite_eq_left hk
  simp [restrict,cut,hk,hu o i k (le_of_not_ge fun hh => hk (mem_shell.mpr hh))]

def cost (L N : ℕ) (ke A R₁ R₂ a b : ℝ) :=
  80*A*Ladder.fee L R₂ (√ke) (√N) a + 10*A*toll L N ke R₁ a b

theorem shift (hr : 1 < r) (hG : 0 < G) (j : U)
    (hV : ∀ y u, idle r (flat (Relay.privateList r j (byAxis I F) V) y u))
    (hT : ∀ y v, ∑ k, ‖flat (Relay.privateList r j (byAxis I F) V) y k v‖^2 ≤ G*‖v‖^2)
    (hψ : State σ N ψ) (hu : ∀ o, Packet d R₁ X P A (u o)) (hw : ∀ o, Packet d R₂ Y Q A (w o))
    (hu' : ∀ o, Receiver.inside d (u o)) (hw' : ∀ o, Receiver.inside d (w o))
    (hb : 0 < b) (hab : b ≤ a) (had : a ≤ d) (hd : d ≤ 1/100) (hL : 1 ≤ a*L)
    (hrd : d ≤ R₁) (hrr : R₁ ≤ R₂) :
    |Receiver.line r F V u w ψ - Receiver.line r F V (restrict a u) (restrict b w) ψ| ≤
      √G*(2*cost L N (kinetic ψ) A R₁ R₂ a b) := by
  have ha := hb.trans_le hab
  have he := value hr G d d j F V u w ψ
  rw [restrict_eq hu',restrict_eq hw'] at he
  rw [←inv_mul_le_iff₀ (by positivity : 0 < √G),
    ←abs_of_pos (by positivity : 0 < (√G)⁻¹),←abs_mul,mul_sub,he,value hr G a b j,
    ←sum_sub_distrib]
  have hM := Fringe.free hr hG hV hT
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g:=fun _ =>
    cost L N (kinetic ψ) A R₁ R₂ a b) ?_).trans_eq ?_)
  · intro o _
    have hm := block_free hM o
    exact (abs_sub_le _ (Spectral.level (Spectral.model ψ
      (samples r G j F V o) (u o) (w o)) a) _).trans
      (add_le_add (lower (hu o) (hw o) hψ hm ha hL had hd hrd hrr)
        (last (hu o) (hw o) hψ hm hb hL hab (had.trans hd) (had.trans hrd)))
  rw [sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat]

end Cutback
end Moat
