module

public import NHBandPoisson.CrossoverCenterPhysicalUniformDeterminant
public import NHBandPoisson.CrossoverBoundedProbabilityMarkedTests

/-! The uniform comparison on bounded tubes yields determinant
convergence in probability and permits bounded marked tests. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal BoundedContinuousFunction Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin (k+1)
local notation "Mat" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "J[" l "]" => Fin (l+1)
local notation "X[" l "]" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)

theorem tendsto_measure_crossoverCenterPhysicalBorderDeterminant_sub_sampled
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)] (μ : ∀ n,Measure (Ω n))
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hSize : ∀ n,3≤l n+1)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n) (hWidth : Tendsto W atTop atTop) {τ : ℝ}
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (u₀ : U) (D B : Mat) (x : ∀ n,Ω n→X[l n]) (γ : ∀ n,Ω n→J[l n]→U)
    (R : ∀ n,Ω n→J[l n]→Mat) (s : ℕ→ℝ) (hs : Tendsto s atTop (𝓝 0)) (hs₀ : ∀ n,0≤s n) :
    let H (n : ℕ) (K : ℝ) : Set (Ω n) := {ω | ginibreOrderedFinProduct (γ n ω)=1 ∧
      (∀ i,‖ginibreFramePhysicalPrefix (x n ω) i‖≤K ∧ ‖(ginibreFramePhysicalPrefix (x n ω) i)⁻¹‖≤K) ∧
      (∀ i,ginibreFrameCoordinateSize (ginibreFrameClosedTangentField (x n ω) i)≤s n ∧
        ‖R n ω i-1‖≤s n ∧ ‖(γ n ω i).val-1‖≤s n)}
    (∀ d>0,∃ K≥(0:ℝ),∀ᶠ n in atTop,μ n (H n K)ᶜ≤ENNReal.ofReal d) →
    ∀ ε>0,Tendsto (fun n ↦ μ n {ω |
      ε<‖crossoverCenterPhysicalBorderDeterminant (x n ω) (ginibreClosedHeightReadout u₀ (γ n ω))
        (R n ω) (W n) D B-crossoverCenterPhysicalSampledDeterminant (x n ω) u₀ (γ n ω) (W n) D B‖})
      atTop (𝓝 0) := by
  intro H hH ε hε
  apply ENNReal.tendsto_nhds_zero.2
  intro d hd
  by_cases ht : d=⊤
  · simp [ht]
  obtain ⟨K,hK,hMass⟩ := hH d.toReal (ENNReal.toReal_pos hd.ne' ht)
  have hNear := eventually_crossoverCenterPhysicalBorderDeterminant_close_to_sampled l hl hSize W hW hWidth
    hTime u₀ D B hK s hs hs₀ hε
  filter_upwards [hMass,hNear] with n hn he
  rw [← ENNReal.ofReal_toReal ht]
  refine (measure_mono (t:=(H n K)ᶜ) ?_).trans hn
  intro ω hω hTube
  have h := he (x n ω) (γ n ω) (R n ω) hTube.1 hTube.2.1 hTube.2.2
  exact (not_lt_of_ge h.le) hω

set_option maxHeartbeats 4550000 in
theorem tendsto_integral_crossoverUniformlyContinuousMarkedTest_sub_zero
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)] (μ : ∀ n,Measure (Ω n))
    {B : ℝ≥0∞} (hB : B≠⊤) (hMass : ∀ᶠ n in atTop,μ n univ≤B)
    (D E w : ∀ n,Ω n→ℂ) (hD : ∀ n,Measurable (D n)) (hE : ∀ n,Measurable (E n)) (hw : ∀ n,Measurable (w n))
    (hClose : ∀ ε>0,Tendsto (fun n ↦ μ n {ω | ε<‖D n ω-E n ω‖}) atTop (𝓝 0))
    {C : ℝ} (hC : 0≤C) (hW : ∀ᶠ n in atTop,∀ ω,‖w n ω‖≤C)
    (f : ℂ→ᵇℂ) (hf : UniformContinuous f) :
    Tendsto (fun n ↦ (∫ ω,w n ω*f (D n ω) ∂μ n)-(∫ ω,w n ω*f (E n ω) ∂μ n)) atTop (𝓝 0) := by
  let D' n (ω : Ω n) := f (D n ω)
  let E' n (ω : Ω n) := f (E n ω)
  let H n (ω : Ω n) := D' n ω-E' n ω
  have hD' (n : ℕ) : Measurable (D' n) := f.continuous.measurable.comp (hD n)
  have hE' (n : ℕ) : Measurable (E' n) := f.continuous.measurable.comp (hE n)
  have hH (n : ℕ) : Measurable (H n) := (hD' n).sub (hE' n)
  have hProb : ∀ e>0,Tendsto (fun n ↦ μ n {ω | e<‖H n ω-0‖}) atTop (𝓝 0) := by
    intro e he
    obtain ⟨r,hr,hNear⟩ := Metric.uniformContinuous_iff.mp hf e he
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hClose (r/2) (half_pos hr))
      (.of_forall fun _ ↦ zero_le)
    refine .of_forall fun n ↦ measure_mono ?_
    intro ω hω
    by_contra hb
    have hDist : dist (D n ω) (E n ω)<r := by
      rw [dist_eq_norm]
      exact (le_of_not_gt hb).trans_lt (half_lt_self hr)
    have hd := hNear hDist
    rw [dist_eq_norm] at hd
    exact (not_lt_of_ge (show ‖H n ω-0‖≤e by simpa only [sub_zero,H,D',E'] using hd.le)) hω
  let A n : Set (Ω n) := univ
  have hErr := tendsto_lintegral_crossoverBoundedTubeNormError_zero μ H hH A
    (fun _ ↦ MeasurableSet.univ) 0 (B:=B.toReal) ENNReal.toReal_nonneg
    (show 0≤‖f‖+‖f‖ by positivity)
    (by simpa only [ENNReal.ofReal_toReal hB] using hMass)
    (.of_forall fun n ω _ ↦ (norm_sub_le _ _).trans
      (add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _))) hProb
  have hInt : ∀ᶠ n in atTop,IntegrableOn (fun x ↦ w n x*D' n x) (A n) (μ n) ∧
      IntegrableOn (fun x ↦ w n x*E' n x) (A n) (μ n) := by
    filter_upwards [hMass,hW] with n hn hBn
    have hFin : μ n (A n)≠⊤ := ne_of_lt (hn.trans_lt hB.lt_top)
    constructor
    · refine Measure.integrableOn_of_bounded (M:=C*‖f‖) hFin ((hw n).mul (hD' n)).aestronglyMeasurable ?_
      exact .of_forall fun x ↦ (norm_mul _ _).trans_le
        (mul_le_mul (hBn x) (f.norm_coe_le_norm _) (norm_nonneg _) hC)
    · refine Measure.integrableOn_of_bounded (M:=C*‖f‖) hFin ((hw n).mul (hE' n)).aestronglyMeasurable ?_
      exact .of_forall fun x ↦ (norm_mul _ _).trans_le
        (mul_le_mul (hBn x) (f.norm_coe_le_norm _) (norm_nonneg _) hC)
  have hResult := tendsto_setIntegral_crossoverBoundedTube_marked_sub_zero μ A
    (fun _ ↦ MeasurableSet.univ) w D' E' hC (hW.mono fun _ h ω _ ↦ h ω) hInt
    (by simpa only [H,sub_zero] using hErr)
  simpa only [A,Measure.restrict_univ,D',E'] using hResult

end NHBandPoisson
