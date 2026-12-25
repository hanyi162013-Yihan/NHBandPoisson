module

public import NHBandPoisson.CrossoverRankOneMixedRadialFubini
public import NHBandPoisson.CrossoverRankOneMixedGradeMeasurable

/-! The full two-source radial integral is a measurable function of
the pinned coordinates, independent of the complementary frame. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "X" => Fin 1 × Fin 1
local notation "P" => X × Fin l
local notation "A" => P ⊕ X
local notation "Prev" => Equiv.symm (finRotate (l+1))

def crossoverRankOneCanonicalMixedSiteDeterminant
    (a z : ℂ) (x : Fin l→ℝ) (y : J→ℝ) (r : J→ℂ) : ℂ :=
  let b := crossoverRankOneFreeArray x
  let D := crossoverRankOneRegularSiteEdge b y r a
  (((l+1:ℕ):ℂ)^2*crossoverNormalBorderSign (P⊕P) (X⊕X))*
    (crossoverRankOneFlatSourcePolynomial x y (z-a) 1 D).eval 1

theorem crossoverRankOneCanonicalMixedSiteDeterminant_eq
    (a z : ℂ) (x : Fin l→ℝ) (y : J→ℝ) (m : ℤ) (hy : (∑ i,y i)=2*Real.pi*(m:ℝ))
    (Q : Matrix A P ℂ) (hQ : Matrix.fromCols Q (ginibreCycleFrameAdjoint l
      (crossoverRankOnePhysicalFrame (crossoverRankOneFreeArray x))*
        ginibreCycleNormalColumns l)∈Matrix.unitaryGroup A ℂ) (r : J→ℂ) :
    crossoverRankOneCanonicalMixedSiteDeterminant a z x y r=
      crossoverRankOneMixedSiteDeterminant (crossoverRankOneFreeArray x) y a z Q r := by
  have h := crossoverRankOneMixedSiteDeterminant_eq_flatSourcePolynomial x y m hy Q r a z 1 one_ne_zero hQ
  simpa only [crossoverRankOneCanonicalMixedSiteDeterminant,crossoverRankOneFreeArray,mul_one] using h.symm

theorem measurable_crossoverRankOneCanonicalMixedSiteDeterminant {Ω : Type*} [MeasurableSpace Ω]
    (hl : 3≤l+1) (a z : ℂ) {x : Ω→Fin l→ℝ} {y : Ω→J→ℝ} {r : Ω→J→ℂ}
    (hx : Measurable x) (hy : Measurable y) (hr : Measurable r) :
    Measurable (fun v ↦ crossoverRankOneCanonicalMixedSiteDeterminant a z (x v) (y v) (r v)) := by
  let D (v : Ω) := crossoverRankOneRegularSiteEdge (crossoverRankOneFreeArray (x v)) (y v) (r v) a
  let F (v : Ω) := crossoverRankOneFlatSourcePolynomial (x v) (y v) (z-a) 1 (D v)
  have hD : Measurable D := measurable_crossoverRankOneRegularSiteEdge hl a
    (continuous_crossoverRankOneFreeArray.measurable.comp hx) hy hr
  have hC (p : ℕ) : Measurable (fun v ↦ (F v).coeff p) :=
    measurable_coeff_crossoverRankOneFlatSourcePolynomial hx hy hD _ _ p
  have hEval (v : Ω) : (F v).eval 1=∑ p∈Finset.range (2*(l+1)+3),(F v).coeff p := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le
      (natDegree_crossoverRankOneFlatSourcePolynomial_le _ _ _ _ _))]
    simp only [one_pow,mul_one]
    rfl
  unfold crossoverRankOneCanonicalMixedSiteDeterminant
  change Measurable (fun v ↦ _*(F v).eval 1)
  simp_rw [hEval]
  exact (Finset.measurable_fun_sum _ fun p _ ↦ hC p).const_mul _

def crossoverRankOneMixedSignedRadialIntegral
    (k : ℕ) (a z : ℂ) (x : Fin l→ℝ) (y : J→ℝ) : ℂ :=
  ∫ r : J→ℝ, (∏ i : J, (((‖z‖^2:ℝ):ℂ)+crossoverRankOneAngularFactor (y (Prev i)) (y i)*(r i:ℂ))^k)*
    crossoverRankOneCanonicalMixedSiteDeterminant a z x y (fun i ↦ (r i:ℂ))
      ∂Measure.pi (fun _ : J ↦ expMeasure (k+1:ℝ))

theorem crossoverRankOneMixedSignedRadialIntegral_eq_integral
    (k : ℕ) (a z : ℂ) (x : Fin l→ℝ) (y : J→ℝ) (m : ℤ) (hy : (∑ i,y i)=2*Real.pi*(m:ℝ))
    (Q : Matrix A P ℂ) (hQ : Matrix.fromCols Q (ginibreCycleFrameAdjoint l
      (crossoverRankOnePhysicalFrame (crossoverRankOneFreeArray x))*
        ginibreCycleNormalColumns l)∈Matrix.unitaryGroup A ℂ) :
    crossoverRankOneMixedSignedRadialIntegral k a z x y=
      ∫ r,crossoverRankOnePhysicalMixedRadialIntegrand k a z (crossoverRankOneFreeArray x) y Q r
        ∂Measure.pi (fun _ : J ↦ expMeasure (k+1:ℝ)) := by
  unfold crossoverRankOneMixedSignedRadialIntegral crossoverRankOnePhysicalMixedRadialIntegrand
  apply integral_congr_ae
  apply ae_of_all
  intro r
  dsimp only
  rw [crossoverRankOneCanonicalMixedSiteDeterminant_eq a z x y m hy Q hQ]

theorem measurable_crossoverRankOneMixedSignedRadialIntegral {Ω : Type*} [MeasurableSpace Ω]
    (hl : 3≤l+1) (k : ℕ) (a z : ℂ) {x : Ω→Fin l→ℝ} {y : Ω→J→ℝ}
    (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun v ↦ crossoverRankOneMixedSignedRadialIntegral k a z (x v) (y v)) := by
  let W := (k+1:ℝ)
  letI : IsProbabilityMeasure (expMeasure W) := isProbabilityMeasure_expMeasure (by unfold W; positivity)
  let r (v : Ω×(J→ℝ)) (i : J) := (v.2 i:ℂ)
  have hr : Measurable r := measurable_pi_iff.mpr fun i ↦
    Complex.continuous_ofReal.measurable.comp ((measurable_pi_apply i).comp measurable_snd)
  have hD := measurable_crossoverRankOneCanonicalMixedSiteDeterminant hl a z
    (hx.comp measurable_fst) (hy.comp measurable_fst) hr
  have hProd : Measurable (fun v : Ω×(J→ℝ) ↦ ∏ i : J,
      (((‖z‖^2:ℝ):ℂ)+crossoverRankOneAngularFactor (y v.1 (Prev i)) (y v.1 i)*r v i)^k) := by
    apply Finset.measurable_prod
    intro i _
    have h₀ : Measurable (fun v : Ω×(J→ℝ) ↦ y v.1 (Prev i)) :=
      (measurable_pi_apply (Prev i)).comp (hy.comp measurable_fst)
    have h₁ : Measurable (fun v : Ω×(J→ℝ) ↦ y v.1 i) :=
      (measurable_pi_apply i).comp (hy.comp measurable_fst)
    unfold crossoverRankOneAngularFactor
    fun_prop
  exact ((hProd.mul hD).stronglyMeasurable.integral_prod_right'
    (ν:=Measure.pi (fun _ : J ↦ expMeasure W))).measurable

end NHBandPoisson
