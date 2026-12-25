module

public import NHBandPoisson.CrossoverSourceCompactChartEnergy
public import NHBandPoisson.CrossoverSourceCompactChartClosure
public import NHBandPoisson.GinibreSpectralBridgeClosedSupport
public import NHBandPoisson.GinibreWeightedAngularChart
public import NHBandPoisson.GinibreSpectralBridgeEnergyMoments

/-! On a fixed small heat chart the decoded increments close exactly.
Extending the logarithms by zero away from the chart preserves the
energy bound and leaves the retained angular integral unchanged. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped Matrix.Norms.Operator BigOperators

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "V[" k "," l "]" => (Fin (l+1)×(Fin k×Fin k)→ℝ)
local notation "Ω[" k "," l "]" => (Fin (l+1)→G[k])

def crossoverRetainedAngularChart {k l : ℕ} (ε : ℝ) : Set Ω[k,l] :=
  {x | ∀ i, ginibreAngularStepEnergy (x i)<ε}

theorem measurableSet_crossoverRetainedAngularChart {k l : ℕ} (ε : ℝ) :
    MeasurableSet (crossoverRetainedAngularChart (k:=k) (l:=l) ε) :=
  measurableSet_ginibreAngularSmallStepChart ε

def crossoverRetainedAngularLog {k l : ℕ} (ε : ℝ) (X : Ω[k,l]→V[k,l]) (x : Ω[k,l]) :
    Fin (l+1)→M[k] :=
  (crossoverRetainedAngularChart ε).indicator (fun y ↦ ginibreCyclicCoordinateMatrix (X y)) x

theorem measurable_crossoverRetainedAngularLog {k l : ℕ} (ε : ℝ) {X : Ω[k,l]→V[k,l]}
    (hX : Measurable X) : Measurable (crossoverRetainedAngularLog ε X) := by
  let : BorelSpace M[k] := inferInstanceAs (BorelSpace (Fin k→Fin k→ℂ))
  apply Measurable.indicator _ (measurableSet_crossoverRetainedAngularChart ε)
  exact measurable_pi_iff.mpr fun i ↦
    (((ginibreHermitianCoordinateMap k).continuous.comp
      (ginibreAngularCoordinateSlice k i).continuous).measurable).comp hX

theorem isHermitian_crossoverRetainedAngularLog {k l : ℕ} (ε : ℝ) (X : Ω[k,l]→V[k,l])
    (x : Ω[k,l]) (i : Fin (l+1)) : (crossoverRetainedAngularLog ε X x i).IsHermitian := by
  by_cases hx : x∈crossoverRetainedAngularChart ε
  · rw [crossoverRetainedAngularLog,Set.indicator_of_mem hx]
    exact isHermitian_ginibreCyclicCoordinateMatrix (X x) i
  · rw [crossoverRetainedAngularLog,Set.indicator_of_notMem hx,Pi.zero_apply]
    exact isHermitian_zero

theorem crossoverRetainedAngularLog_eq_on_chart {k l : ℕ} {ε : ℝ} (X : Ω[k,l]→V[k,l]) (x : Ω[k,l])
    (hx : x∈crossoverRetainedAngularChart ε) :
    crossoverRetainedAngularLog ε X x = ginibreCyclicCoordinateMatrix (X x) :=
  Set.indicator_of_mem hx _

theorem measurable_crossoverRetainedAngularIncrements {k l : ℕ} (ε : ℝ)
    {X : Ω[k,l]→V[k,l]} (hX : Measurable X) :
    Measurable (fun (x : Ω[k,l]) (i : Fin (l+1)) ↦ ginibreHermitianExponential
      (crossoverRetainedAngularLog ε X x i) (isHermitian_crossoverRetainedAngularLog ε X x i)) := by
  let : BorelSpace M[k] := inferInstanceAs (BorelSpace (Fin k→Fin k→ℂ))
  have hExp : Continuous (fun Z : M[k] ↦ ginibreMatrixExponential (Complex.I • Z)) :=
    (show Continuous (ginibreMatrixExponential (k:=k)) from NormedSpace.exp_continuous).comp
      (continuous_const_smul Complex.I)
  refine measurable_pi_iff.mpr fun i ↦ Measurable.subtype_mk ?_
  exact hExp.measurable.comp ((measurable_pi_apply i).comp (measurable_crossoverRetainedAngularLog ε hX))

theorem crossoverRetainedAngularLog_bounds {k l : ℕ} {b C d e ε : ℝ}
    (hb : 0≤b) (hb' : b<1) (hC : 0≤C) (hd : 0≤d) (he : ε≤e)
    (ζ : G[k]→M[k]) (hHerm : ∀ u,(ζ u).IsHermitian)
    (hLog : ∀ u,ginibreAngularStepEnergy u<e →
      ginibreMatrixExponential (Complex.I • ζ u)=u.val)
    (hCut : ∀ u,‖ζ u‖≤Real.pi/((k:ℝ)+1))
    (X : Ω[k,l]→V[k,l])
    (hSize : ∀ x ∈ crossoverRetainedAngularChart ε, ∀ i,
      ginibreMatrixOperatorNorm (ginibreCyclicCoordinateMatrix (X x) i)≤d)
    (hMem : ∀ x i,‖ginibreCyclicCoordinateMatrix (X x) i‖≤
      C*ginibreGeometricMemory (finRotate (l+1)).symm b (fun j ↦ ‖ζ (x j)‖) i) :
    let ξ := crossoverRetainedAngularLog ε X
    (∀ x i,ginibreMatrixOperatorNorm (ξ x i)≤d) ∧
    (∀ x,(∑ i,(ginibreMatrixOperatorNorm (ξ x i))^2)≤
      ((C/(1-b))^2*(((k:ℝ)*(Real.pi/2))^2))*ginibreTotalStepEnergy x) := by
  intro ξ
  have hPt (x : Ω[k,l]) : (∀ i,ginibreMatrixOperatorNorm (ξ x i)≤d) ∧
      (∑ i,(ginibreMatrixOperatorNorm (ξ x i))^2)≤
        ((C/(1-b))^2*(((k:ℝ)*(Real.pi/2))^2))*ginibreTotalStepEnergy x := by
    by_cases hx : x∈crossoverRetainedAngularChart ε
    · have hξ : ξ x=ginibreCyclicCoordinateMatrix (X x) := crossoverRetainedAngularLog_eq_on_chart X x hx
      rw [hξ]
      exact ⟨hSize x hx,sum_sq_crossoverSourceCompact_log_le_energy (finRotate (l+1)).symm hb hb' hC
        x (ζ ∘ x) (ginibreCyclicCoordinateMatrix (X x)) (fun _ ↦ hHerm _)
        (fun i ↦ (hLog _ ((hx i).trans_le he)).symm) (fun _ ↦ hCut _) (hMem x)⟩
    · have hξ : ξ x=0 := Set.indicator_of_notMem hx _
      rw [hξ]
      refine ⟨fun i ↦ by simpa only [Pi.zero_apply,ginibreMatrixOperatorNorm,norm_zero] using hd,?_⟩
      simp only [Pi.zero_apply,ginibreMatrixOperatorNorm,norm_zero,zero_pow (by decide : (2:ℕ)≠0),Finset.sum_const_zero]
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (Finset.sum_nonneg fun i _ ↦ ginibreAngularStepEnergy_nonneg (x i))
  exact ⟨fun x ↦ (hPt x).1,fun x ↦ (hPt x).2⟩

theorem ae_crossoverRetainedAngularLog_closed {k l : ℕ} {ε : ℝ} (t : ℝ)
    (X : Ω[k,l]→V[k,l])
    (hClosed : ∀ x ∈ crossoverRetainedAngularChart ε, ginibreOrderedFinProduct x=1 →
      ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements (X x))=1) :
    ∀ᵐ x ∂(ginibreSpectralHeatBridge k t l).restrict (crossoverRetainedAngularChart ε),
      ginibreOrderedFinProduct (fun i ↦ ginibreHermitianExponential (crossoverRetainedAngularLog ε X x i)
        (isHermitian_crossoverRetainedAngularLog ε X x i))=1 := by
  filter_upwards [ae_restrict_mem (measurableSet_crossoverRetainedAngularChart ε),
    ae_restrict_of_ae (ae_ginibreSpectralHeatBridge_product_one k t l)] with x hx hc
  convert hClosed x hx hc using 2
  funext i
  apply Subtype.ext
  change ginibreMatrixExponential (Complex.I • crossoverRetainedAngularLog ε X x i)=
    ginibreMatrixExponential (Complex.I • ginibreCyclicCoordinateMatrix (X x) i)
  rw [crossoverRetainedAngularLog_eq_on_chart X x hx]

end NHBandPoisson
