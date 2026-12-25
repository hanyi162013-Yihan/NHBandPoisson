module

public import NHBandPoisson.Definition19Source
public import NHBandPoisson.CrossoverConeMatrixBridgeMesh
public import NHBandPoisson.CrossoverConeCongruenceMetric
public import NHBandPoisson.CrossoverCompactFrobeniusTracePairing
public import NHBandPoisson.CrossoverSourceScalarContraction
public import NHBandPoisson.CrossoverCompactCubicTensorMoment

/-! The positive path in Definition 1.9 has the pinned heat law on the
positive Hermitian cone. Evaluation at all ordered interior time grids
determines the law on continuous paths. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Matrix.Norms.Elementwise Topology ComplexOrder

namespace NHBandPoisson

variable {k : ℕ}
local notation "I" => Fin (k+1)
local notation "M" => Matrix I I ℂ
local notation "X" => (C(unitInterval,I → ℝ) × C(unitInterval,I → I → ℂ))
local notation "Path" => C(unitInterval,M)

/-- Restrict the unnormalized frame to the time interval of the bridge. -/
def definition19FramePath (x : X) : Path :=
  ⟨fun t ↦ definition19Frame x t, (definition19Frame_continuous x).comp continuous_subtype_val⟩

theorem definition19FramePath_eq_readout :
    definition19FramePath (k:=k) = crossoverCholeskyConeReadout (k+1) := by
  funext x
  apply ContinuousMap.ext
  intro s
  change Matrix.of (crossoverQuadraticGramPath (k+1) x (projIcc 0 1 zero_le_one s)) = _
  rw [projIcc_of_mem zero_le_one s.property]
  rfl

theorem continuous_definition19FramePath : Continuous (definition19FramePath (k:=k)) := by
  rw [definition19FramePath_eq_readout]
  exact continuous_crossoverCholeskyConeReadout _

/-- The pushforward of the pin in Cholesky coordinates is the cone bridge.
The choice of diagonal drift v has no effect at the fixed identity endpoint. -/
theorem definition19Frame_law {T : ℝ} (hT : 0 < T) (v : ℕ → ℝ) :
    (crossoverCholeskyEndpointBridge hT v k (crossoverCholeskyEndpointZero k)).map
      (definition19FramePath (k:=k)) = crossoverPinnedWeylConeBridgeLaw hT k := by
  rw [definition19FramePath_eq_readout, crossoverPinnedWeylConeBridgeLaw_eq_endpointBridge hT v k]

theorem definition19Frame_loop {T : ℝ} (hT : 0 < T) (v : ℕ → ℝ) :
    ∀ᵐ x ∂(crossoverCholeskyEndpointBridge hT v k (crossoverCholeskyEndpointZero k) : Measure X),
      definition19Frame x 0 = 1 ∧ definition19Frame x 1 = 1 := by
  have hs : MeasurableSet {p : Path | p 0 = 1 ∧ p 1 = 1} :=
    ((isClosed_eq (continuous_eval_const (0:unitInterval)) continuous_const).inter
      (isClosed_eq (continuous_eval_const (1:unitInterval)) continuous_const)).measurableSet
  have h := ae_crossoverPinnedWeylConeBridgeLaw_loop hT k
  rw [← definition19Frame_law hT v (k:=k), ProbabilityMeasure.toMeasure_map] at h
  exact (ae_map_iff continuous_definition19FramePath.measurable.aemeasurable hs).mp h

/-- The pin used in the correlation integral is uniquely specified by the
finite-dimensional distributions of the analytic cone heat bridge. -/
theorem definition19Frame_law_iff {T : ℝ} (hT : 0 < T) (v : ℕ → ℝ)
    (ρ : ProbabilityMeasure Path) :
    ρ = (crossoverCholeskyEndpointBridge hT v k (crossoverCholeskyEndpointZero k)).map
      (definition19FramePath (k:=k)) ↔
    ∀ (n : ℕ) (t : Fin (n+1) → unitInterval) (h₀ : ∀ i, 0<t i) (h₁ : ∀ i, t i<1)
      (ht : StrictMono t), (ρ : Measure Path).map (fun p i ↦ p (t i)) =
        (crossoverConeHeatBridgeMatrixMeshLaw hT k n t h₀ h₁ ht).map (fun xs i ↦ (xs i).val) := by
  rw [definition19Frame_law]
  constructor
  · rintro rfl
    exact map_crossoverPinnedWeylConeBridgeLaw_ambient_matrix_mesh hT k
  · exact eq_crossoverPinnedWeylConeBridgeLaw_of_matrix_mesh hT k ρ

/-! The time normalization is checked on the free transition kernel
appearing in `crossoverConeHeatBridgeKernel`. We express the Laplacian as
the trace of the covariant Hessian in an orthonormal tangent frame. For
the cone metric the acceleration correction in direction V at P is
V P⁻¹ V. Its sum over the frame is (k+1) P. -/

local notation "K" => GinibreHermitianComponent (k+1)
local notation "Cone" => CrossoverPositiveCone (k+1)

def definition19ConeAxis (P : Cone) (d : K) : M :=
  crossoverConeFactorCongruence (crossoverPositiveConeCholeskyFactor k P)
    (crossoverConeGramAxisDirection d)

private theorem factor_unit (P : Cone) : IsUnit (crossoverPositiveConeCholeskyFactor k P) :=
  isUnit_of_mul_isUnit_left ((crossoverPositiveConeCholeskyFactor_gram k P).symm ▸ P.property.isUnit)

theorem definition19ConeAxis_hermitian (P : Cone) (d : K) :
    (definition19ConeAxis P d).IsHermitian := by
  let A := crossoverPositiveConeCholeskyFactor k P
  let H := crossoverConeGramAxisDirection d
  change ((A * H) * Aᴴ)ᴴ = (A * H) * Aᴴ
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, H,
    (isHermitian_crossoverConeGramAxisDirection d).eq, Matrix.mul_assoc]

/-- The tangent axes at P are orthonormal for the metric in Definition 1.9. -/
theorem definition19ConeAxis_metric (P : Cone) (d e : K) :
    crossoverConeMetricPairing P.val (definition19ConeAxis P d) (definition19ConeAxis P e) =
      if d = e then 1 else 0 := by
  let A := crossoverPositiveConeCholeskyFactor k P
  have h := crossoverConeMetricPairing_congruence (1:M) (crossoverConeGramAxisDirection d)
    (crossoverConeGramAxisDirection e) A ((Matrix.isUnit_iff_isUnit_det _).mp (factor_unit P))
  have hp : A * Aᴴ = P.val := crossoverPositiveConeCholeskyFactor_gram k P
  rw [Matrix.mul_one, hp] at h
  refine h.trans ?_
  rw [crossoverConeMetricPairing, inv_one, Matrix.one_mul, Matrix.one_mul,
    crossoverConeGramAxisDirection_eq_compactBasis, crossoverConeGramAxisDirection_eq_compactBasis,
    crossoverCompactHermitianBasis, crossoverCompactHermitianBasis,
    trace_re_crossoverCompactFrobeniusCoordinates_mul]
  simp [Pi.single_apply, (ginibreHermitianRealIndex (k+1)).injective.eq_iff, eq_comm]

theorem definition19ConeAxis_span (P : Cone) (V : M) (hV : V.IsHermitian) :
    ∃ x : K → ℝ, V = ∑ d, x d • definition19ConeAxis P d := by
  let A := crossoverPositiveConeCholeskyFactor k P
  let L := crossoverConeFactorCongruence A
  let U := A⁻¹ * V * (A⁻¹)ᴴ
  have hA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp (factor_unit P)
  have hU : U.IsHermitian := by
    change Uᴴ = U
    simp only [U, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hV.eq, Matrix.mul_assoc]
  have he : V = L U := by
    change V = A * (A⁻¹ * V * (A⁻¹)ᴴ) * Aᴴ
    rw [← Matrix.mul_assoc A, ← Matrix.mul_assoc A, Matrix.mul_nonsing_inv _ hA,
      Matrix.one_mul, Matrix.mul_assoc, ← Matrix.conjTranspose_mul, Matrix.mul_nonsing_inv _ hA,
      Matrix.conjTranspose_one, Matrix.mul_one]
  let x := crossoverCompactFrobeniusReadout (k+1) U
  let e := ginibreHermitianRealIndex (k+1)
  refine ⟨fun d ↦ x (e d), he.trans ?_⟩
  have hx : U = ∑ d, x (e d) • crossoverConeGramAxisDirection d := by
    simp_rw [crossoverConeGramAxisDirection_eq_compactBasis]
    rw [← crossoverCompactFrobeniusCoordinates_readout (k+1) U hU,
      crossoverCompactFrobeniusCoordinates_sum_basis]
    exact (e.sum_comp (fun j ↦ x j • crossoverCompactHermitianBasis (k+1) j)).symm
  rw [hx, map_sum]
  simp only [map_smul]
  rfl

theorem definition19ConeAxis_acceleration_sum (P : Cone) :
    (∑ d, definition19ConeAxis P d * P.val⁻¹ * definition19ConeAxis P d)
      = ((k+1:ℕ):ℝ) • P.val := by
  let A := crossoverPositiveConeCholeskyFactor k P
  let L := crossoverConeFactorCongruence A
  have hA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp (factor_unit P)
  have hB : IsUnit Aᴴ.det := by rw [Matrix.det_conjTranspose]; exact hA.star
  have hp : A * Aᴴ = P.val := crossoverPositiveConeCholeskyFactor_gram k P
  have hY : Aᴴ * P.val⁻¹ * A = 1 := by
    rw [← hp, Matrix.mul_inv_rev, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hB,
      Matrix.one_mul, Matrix.nonsing_inv_mul _ hA]
  have hs (d : K) : definition19ConeAxis P d * P.val⁻¹ * definition19ConeAxis P d =
      L ((crossoverConeGramAxisDirection d)^2) := by
    let H := crossoverConeGramAxisDirection d
    change (A * H * Aᴴ) * P.val⁻¹ * (A * H * Aᴴ) = A * H^2 * Aᴴ
    calc
      _ = A * H * (Aᴴ * P.val⁻¹ * A) * H * Aᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hY,Matrix.mul_one,pow_two,Matrix.mul_assoc A]
  have hsum : (∑ d : K, (crossoverConeGramAxisDirection d)^2) = ((k+1:ℕ):ℝ) • (1:M) := by
    simp_rw [crossoverConeGramAxisDirection_eq_compactBasis]
    have hh := (ginibreHermitianRealIndex (k+1)).sum_comp
      (fun j ↦ (crossoverCompactHermitianBasis (k+1) j)^2)
    refine hh.trans ?_
    rw [sum_crossoverCompactHermitianBasis_sq, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  simp_rw [hs]
  rw [← map_sum, hsum, map_smul]
  change _ • (A * 1 * Aᴴ) = _
  rw [Matrix.mul_one, hp]

section Connection

open scoped Matrix.Norms.L2Operator

private theorem definition19_inverse_line (P : Cone) (D : M) :
    HasDerivAt (fun t : ℝ ↦ (P.val + t • D)⁻¹) (-(P.val⁻¹ * D * P.val⁻¹)) 0 := by
  let f (t : ℝ) := P.val + t • D
  have hf : HasDerivAt f D 0 := by
    let L := (ContinuousLinearMap.id ℝ ℝ).smulRight D
    have hL : L 1 = D := one_smul ℝ D
    rw [← hL]
    exact L.hasDerivAt.const_add P.val
  have he : f 0 = P.val := by simp [f]
  have hu : IsUnit (f 0) := he.symm ▸ P.property.isUnit
  have h := (hasFDerivAt_ringInverse (𝕜:=ℝ) hu.unit).comp_hasDerivAt (0:ℝ) hf
  have hm : (↑hu.unit⁻¹ : M) = P.val⁻¹ := by rw [Matrix.coe_units_inv, IsUnit.unit_spec, he]
  simp only [_root_.neg_apply, ContinuousLinearMap.mulLeftRight_apply, hm] at h
  simpa only [Matrix.nonsing_inv_eq_ringInverse, Function.comp_def, f] using h

/-- Directional derivative of the cone metric for constant matrix fields. -/
theorem definition19Cone_metric_derivative (P : Cone) (D V W : M) :
    let R := P.val⁻¹
    HasDerivAt (fun t : ℝ ↦ crossoverConeMetricPairing (P.val + t • D) V W)
      (-((R*D)*(R*V)*(R*W)).trace.re - ((R*V)*(R*D)*(R*W)).trace.re) 0 := by
  intro R
  let Tr := Complex.reCLM.comp (Matrix.traceLinearMap I ℝ ℂ).toContinuousLinearMap
  have hi := definition19_inverse_line P D
  have h := Tr.hasFDerivAt.comp_hasDerivAt (0:ℝ) ((hi.mul_const V).mul (hi.mul_const W))
  simp only [zero_smul, add_zero] at h
  have h' : HasDerivAt (fun t : ℝ ↦ crossoverConeMetricPairing (P.val + t • D) V W)
      (Tr ((-(R * D * R) * V) * (R * W) + R * V * (-(R * D * R) * W))) 0 := h
  rw [map_add, neg_mul, neg_mul, neg_mul, mul_neg, map_neg, map_neg] at h'
  have htrace (A : M) : Tr A = A.trace.re := rfl
  simpa only [htrace, Matrix.mul_assoc, sub_eq_add_neg] using h'

end Connection

/-- The diagonal Koszul identity for constant fields determines the
Christoffel term Γ(V,V) = −V P⁻¹ V for the cone metric. -/
theorem definition19Cone_koszul (P : Cone) (V W : M) :
    2 * crossoverConeMetricPairing P.val (-(V * P.val⁻¹ * V)) W =
      2 * deriv (fun t : ℝ ↦ crossoverConeMetricPairing (P.val + t • V) V W) 0 -
        deriv (fun t : ℝ ↦ crossoverConeMetricPairing (P.val + t • W) V V) 0 := by
  rw [(definition19Cone_metric_derivative P V V W).deriv,
    (definition19Cone_metric_derivative P W V V).deriv]
  let A := P.val⁻¹ * V
  let B := P.val⁻¹ * W
  have h₁ : (B*A*A).trace = (A*A*B).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm B]
  have h₂ : (A*B*A).trace = (A*A*B).trace := by
    rw [Matrix.trace_mul_comm (A*B), ← Matrix.mul_assoc]
  have he : P.val⁻¹ * (-(V * P.val⁻¹ * V)) = -(A*A) := by
    simp only [A, mul_neg, Matrix.mul_assoc]
  rw [crossoverConeMetricPairing, he, neg_mul, Matrix.trace_neg, Complex.neg_re, h₁, h₂]
  ring

/-- Trace of the Hessian in the orthonormal tangent axes of the Hermitian cone. -/
def definition19ConeLaplacian (P : Cone) (g : M → ℝ) : ℝ :=
  ∑ d, let V := definition19ConeAxis P d
       fderiv ℝ (fderiv ℝ g) P.val V V + fderiv ℝ g P.val (V * P.val⁻¹ * V)

/-- In unit time the free kernel under the bridge has generator T Δ/2. -/
theorem definition19Cone_generator {T : ℝ} (hT : 0 < T) (P : Cone) (g : M → ℝ)
    (hg : ContDiff ℝ 3 g) {C : ℝ} (hC : ∀ y, ‖g y‖ ≤ C) :
    Tendsto (fun s : ℝ ↦ ((∫ Q : Cone, g Q.val ∂crossoverFreeWeylConeKernel (T*s) k P)
      - g P.val)/s) (𝓝[>] (0:ℝ)) (𝓝 (T/2 * definition19ConeLaplacian P g)) := by
  let A := crossoverPositiveConeCholeskyFactor k P
  have hG : T * crossoverConeMatrixGeneratorAtFactor A g = T/2 * definition19ConeLaplacian P g := by
    have hp : A * Aᴴ = P.val := crossoverPositiveConeCholeskyFactor_gram k P
    unfold crossoverConeMatrixGeneratorAtFactor definition19ConeLaplacian
    dsimp only
    rw [hp, Finset.sum_add_distrib, ← map_sum, definition19ConeAxis_acceleration_sum, map_smul,
      smul_eq_mul]
    unfold definition19ConeAxis
    dsimp only [A]
    ring
  have hS : Tendsto (fun s : ℝ ↦ T*s) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    have h₀ : Tendsto (fun s : ℝ ↦ s) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    refine ⟨by simpa using h₀.const_mul T, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact mul_pos hT hs
  rw [← hG]
  apply (((tendsto_crossoverFreeWeylConeKernel_generator k P g hg hC).comp hS).const_mul T).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 0 < s := hs
  dsimp only [Function.comp_apply]
  field_simp

end NHBandPoisson
