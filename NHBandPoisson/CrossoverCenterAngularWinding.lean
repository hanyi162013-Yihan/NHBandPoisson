module

public import NHBandPoisson.CrossoverCenterAngularDeterminantLimit
public import NHBandPoisson.CrossoverSourceCompactTraceWindingSign

/-! On the closed compact chart the linear phase of the center
angular determinant is exactly the determinant winding sign. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Kronecker Topology

namespace NHBandPoisson

variable {k l : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "V" => (Fin (l+1)×(Fin k×Fin k)→ℝ)
local notation "P" => Matrix (Fin k×Fin k) (Fin k×Fin k) ℂ

theorem trace_ginibreCenterInverse_mul_angularLinear (Y : Fin (l+1)→M) :
    let A := ginibreFlatAugmentedSiteEdge (l+1) 0 ⊗ₖ (1:P)
    (A⁻¹*crossoverCenterAngularEdgePerturbation (fun i ↦ (-Complex.I) • Y i)).trace =
      ((k:ℂ)/2)*(-Complex.I)*(∑ i,(Y i).trace) := by
  intro A
  let G := ginibreFlatAugmentedSiteEdge (l+1) 0
  have hG : IsUnit G.det :=
    (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le l 0
      (by norm_num : (0:ℝ)<1) (by simp)).1
  have hCoeff := ginibreFlatAngularTraceCoefficient_eq_half k 0 hG
  have h := trace_ginibreCenterInverse_mul_angularEdge (fun i ↦ (-Complex.I) • Y i)
  change (A⁻¹*crossoverCenterAngularEdgePerturbation (fun i ↦ (-Complex.I) • Y i)).trace =
    (k:ℂ)*((2/9)*G⁻¹ (.inr 0) (.inr 0)+(1/9)*G⁻¹ (.inr 1) (.inr 0))*
      (∑ i, ((-Complex.I) • Y i).trace) at h
  rw [h]
  simp only [Matrix.trace_smul, smul_eq_mul, ← Finset.mul_sum]
  have hFlat : (k:ℂ)*((2/9)*G⁻¹ (.inr 0) (.inr 0)+(1/9)*G⁻¹ (.inr 1) (.inr 0)) =
      ginibreFlatAngularTraceCoefficient l k 0 := by
    simp only [ginibreFlatAngularTraceCoefficient, ← show G=ginibreFlatAugmentedSiteEdge (l+1) 0 from rfl,
      star_zero, neg_zero, mul_zero, zero_mul, zero_add]
    ring
  rw [hFlat, hCoeff, mul_assoc]

theorem exp_trace_ginibreCenterInverse_mul_angularLinear_eq_windingSign (X : V)
    (hClosed : ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements X)=1) :
    let A := ginibreFlatAugmentedSiteEdge (l+1) 0 ⊗ₖ (1:P)
    let Y := ginibreCyclicCoordinateMatrix X
    Complex.exp ((A⁻¹*crossoverCenterAngularEdgePerturbation (fun i ↦ (-Complex.I) • Y i)).trace) =
      (-1:ℂ)^((k:ℤ)*crossoverSourceCircleLoopWinding (crossoverSourceCompactDecodedTraceLoop X hClosed)) := by
  intro A Y
  rw [trace_ginibreCenterInverse_mul_angularLinear]
  have hG := (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le l 0
    (by norm_num : (0:ℝ)<1) (by simp)).1
  have hTrace (i : Fin (l+1)) : ((Y i).trace.re:ℂ)=(Y i).trace := by
    have hc := Matrix.trace_conjTranspose (Y i)
    rw [(isHermitian_ginibreCyclicCoordinateMatrix X i).eq] at hc
    have him := congrArg Complex.im hc
    simp only [Complex.star_def, Complex.conj_im] at him
    exact Complex.ext rfl (by change 0=(Y i).trace.im; linarith only [him])
  have h := exp_crossoverSourceCompactDecodedFlatPhase_eq_windingSign 0 hG X hClosed
  rw [ginibreFlatAngularTraceCoefficient_eq_half k 0 hG] at h
  change Complex.exp ((k:ℂ)/2*(-Complex.I)*∑ i, ((Y i).trace.re:ℂ)) = _ at h
  simpa only [hTrace] using h

/-- The angular-only center determinant divided by the flat determinant,
with its exact winding phase retained. -/
def crossoverCenterAngularDeterminant (Y : Fin (l+1)→M) : ℂ :=
  let U (i : Fin (l+1)) := ginibreMatrixExponential ((-Complex.I) • Y i)
  let A := ginibreFlatAugmentedSiteEdge (l+1) 0 ⊗ₖ (1:P)
  let D := crossoverLocalGaugedAugmented (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) U 0
  D.det/A.det

theorem crossoverCenterAngularDeterminant_eq_windingSign_mul (X : V)
    (hClosed : ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements X)=1) :
    let Y := ginibreCyclicCoordinateMatrix X
    crossoverCenterAngularDeterminant Y =
      (-1:ℂ)^((k:ℤ)*crossoverSourceCircleLoopWinding (crossoverSourceCompactDecodedTraceLoop X hClosed))*
        crossoverCenterAngularDeterminantPhaseRemoved Y := by
  intro Y
  let A := ginibreFlatAugmentedSiteEdge (l+1) 0 ⊗ₖ (1:P)
  let z := (A⁻¹*crossoverCenterAngularEdgePerturbation (fun i ↦ (-Complex.I) • Y i)).trace
  have h := exp_trace_ginibreCenterInverse_mul_angularLinear_eq_windingSign X hClosed
  change Complex.exp z = _ at h
  rw [← h]
  unfold crossoverCenterAngularDeterminant crossoverCenterAngularDeterminantPhaseRemoved
  let D := crossoverLocalGaugedAugmented (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
    (fun i ↦ ginibreMatrixExponential ((-Complex.I) • Y i)) 0
  change D.det/A.det=Complex.exp z*(D.det/(A.det*Complex.exp z))
  rw [div_mul_eq_div_div, mul_comm (Complex.exp z), div_mul_cancel₀ _ (Complex.exp_ne_zero z)]

/-- Multiplying by the winding sign removes the exact phase on every
closed chart event where it is defined. -/
theorem tendsto_measureReal_crossoverCenterAngularDeterminant_signed
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (k : ℕ) (l : ℕ→ℕ) (X : ∀ n, Ω n→(Fin (l n+1)×(Fin k×Fin k)→ℝ))
    (E : ∀ n, Set (Ω n))
    (hClosed : ∀ n x, x∈E n → ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements (X n x))=1)
    (c : ℂ)
    (hLimit : ∀ e>0, Tendsto (fun n ↦ (μ n).real {x | e<‖crossoverCenterAngularDeterminantPhaseRemoved
      (ginibreCyclicCoordinateMatrix (X n x))-c‖}) atTop (𝓝 0)) :
    ∀ e>0, Tendsto (fun n ↦ (μ n).real {x | ∃ hx : x∈E n,
      e<‖crossoverCenterAngularDeterminant (ginibreCyclicCoordinateMatrix (X n x))-
        (-1:ℂ)^((k:ℤ)*crossoverSourceCircleLoopWinding
          (crossoverSourceCompactDecodedTraceLoop (X n x) (hClosed n x hx)))*c‖}) atTop (𝓝 0) := by
  intro e he
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono ?_ (measure_ne_top _ _)) (hLimit e he)
  rintro x ⟨hx,h⟩
  let w := (k:ℤ)*crossoverSourceCircleLoopWinding
    (crossoverSourceCompactDecodedTraceLoop (X n x) (hClosed n x hx))
  let Y := ginibreCyclicCoordinateMatrix (X n x)
  change e<‖crossoverCenterAngularDeterminant Y-(-1:ℂ)^w*c‖ at h
  have hDet : crossoverCenterAngularDeterminant Y=(-1:ℂ)^w*crossoverCenterAngularDeterminantPhaseRemoved Y :=
    crossoverCenterAngularDeterminant_eq_windingSign_mul (X n x) (hClosed n x hx)
  rw [hDet, ← mul_sub, norm_mul, norm_zpow, norm_neg, norm_one, _root_.one_zpow, one_mul] at h
  exact h

end NHBandPoisson
