module

public import NHBandPoisson.CrossoverArcOrderedWindingFubini

/-! The direct alternating products of the two bridge fields give the
chronological winding word, including an arbitrary spatial multiplier. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped BigOperators

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "V[" n "]" => (Fin (2*n)→ℝ)

def crossoverArcBridgePhase (m : ℤ) (f : P×P) (u : unitInterval) : ℂ :=
  -(f.1 u:ℂ)+Complex.I*(f.2 u:ℂ)+2*(Real.pi:ℂ)*Complex.I*(m:ℂ)*(u.1:ℂ)

def crossoverArcBridgePhaseOnLine (m : ℤ) (f : P×P) (t : ℝ) : ℂ :=
  crossoverArcBridgePhase m f (projIcc 0 1 zero_le_one t)

theorem continuous_crossoverArcBridgePhaseOnLine (m : ℤ) (f : P×P) :
    Continuous (crossoverArcBridgePhaseOnLine m f) := by
  have hClip : Continuous (projIcc (0:ℝ) 1 zero_le_one) := continuous_projIcc
  unfold crossoverArcBridgePhaseOnLine crossoverArcBridgePhase
  exact (((Complex.continuous_ofReal.comp (f.1.continuous.comp hClip)).neg).add
      (continuous_const.mul (Complex.continuous_ofReal.comp (f.2.continuous.comp hClip)))).add
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_subtype_val.comp hClip)))

theorem sum_crossoverArcBridgePhase_sub {I : Type*} [Fintype I]
    (m : ℤ) (f : P×P) (a b : I→unitInterval) :
    (∑ i,(crossoverArcBridgePhase m f (b i)-crossoverArcBridgePhase m f (a i)))=
      -(crossoverArcBridgeIncrementSum a b f.1:ℂ)+Complex.I*(crossoverArcBridgeIncrementSum a b f.2:ℂ)+
        2*(Real.pi:ℂ)*Complex.I*(m:ℂ)*((∑ i,((b i:ℝ)-a i):ℝ):ℂ) := by
  unfold crossoverArcBridgeIncrementSum crossoverArcBridgePhase
  push_cast
  simp only [Finset.mul_sum,← Finset.sum_neg_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

def crossoverArcBridgeMarkProduct {n : ℕ} (reverse : Bool) (h : ℝ→ℂ) (t : V[n]) : ℂ :=
  ∏ i, h (t (if reverse then crossoverArcOrderedPairRight n i else crossoverArcOrderedPairLeft n i))

theorem measurable_crossoverArcBridgeMarkProduct {n : ℕ} (reverse : Bool) (h : ℝ→ℂ)
    (hh : Measurable h) : Measurable (crossoverArcBridgeMarkProduct (n:=n) reverse h) := by
  unfold crossoverArcBridgeMarkProduct
  exact Finset.measurable_fun_prod _ fun _ _ ↦ hh.comp (measurable_pi_apply _)

theorem norm_crossoverArcBridgeMarkProduct_le_one {n : ℕ} (reverse : Bool) (h : ℝ→ℂ)
    (hh : ∀ t∈Icc (0:ℝ) 1,‖h t‖≤1) {t : V[n]}
    (ht : t∈crossoverArcOrderedTimeSimplex (2*n) 0 1) :
    ‖crossoverArcBridgeMarkProduct reverse h t‖≤1 := by
  rw [crossoverArcBridgeMarkProduct,norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ hh _ (ht.2 _))

theorem crossoverArcBridgeWindingWord_eq_phaseProduct {n : ℕ}
    (T : ℝ) (m : ℤ) (reverse : Bool) (h : ℝ→ℂ) (t : V[n]) (f : P×P) :
    let q (x : ℝ) := Complex.exp (crossoverArcBridgePhaseOnLine m f x)
    let p (x : ℝ) := h x*Complex.exp (-crossoverArcBridgePhaseOnLine m f x)
    let A := if reverse then p else q
    let B := if reverse then q else p
    Complex.exp (-2*(Real.pi:ℂ)^2*(m:ℂ)^2/(T:ℂ))*
      crossoverArcAlternatingSampleProduct (2*n) A B t =
      crossoverArcBridgeMarkProduct reverse h t*crossoverArcOrderedBridgeWindingWord T m reverse t f := by
  intro q p A B
  let ψ := crossoverArcBridgePhaseOnLine m f
  have hProduct :
      crossoverArcAlternatingSampleProduct (2*n) A B t =
        crossoverArcBridgeMarkProduct reverse h t*
          Complex.exp (∑ i,(crossoverArcBridgePhase m f (crossoverArcOrderedBridgeEnd reverse t i)-
            crossoverArcBridgePhase m f (crossoverArcOrderedBridgeStart reverse t i))) := by
    cases reverse
    · have H := crossoverArcAlternatingSampleProduct_even_eq_marked_exponential n (fun _ ↦ 1) h ψ t
      simpa only [A,B,p,q,ψ,crossoverArcBridgeMarkProduct,crossoverArcOrderedBridgeEnd,
        crossoverArcOrderedBridgeStart,Bool.false_eq_true,Bool.not_false,ite_false,ite_true,
        crossoverArcBridgePhaseOnLine,one_mul] using H
    · have H := crossoverArcAlternatingSampleProduct_even_eq_marked_exponential n h (fun _ ↦ 1)
        (fun x ↦ -ψ x) t
      simpa only [A,B,p,q,ψ,crossoverArcBridgeMarkProduct,crossoverArcOrderedBridgeEnd,
        crossoverArcOrderedBridgeStart,Bool.not_true,Bool.false_eq_true,ite_false,ite_true,
        crossoverArcBridgePhaseOnLine,one_mul,mul_one,sub_eq_add_neg,neg_neg,add_comm] using H
  rw [hProduct,sum_crossoverArcBridgePhase_sub,mul_left_comm,← Complex.exp_add]
  congr 2
  unfold crossoverArcOrderedWindingExponent crossoverArcOrderedBridgeSpan
  ring

end NHBandPoisson
