module

public import NHBandPoisson.CrossoverCompactCoupledStepEnergy
public import NHBandPoisson.CrossoverCompactHeatLogStandardLaw
public import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov

/-! When a heat step matches a small Gaussian exponential, their
Hermitian logarithms agree exactly. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Matrix
open scoped BigOperators ENNReal NNReal Topology Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "G" => ComplexUnitary (Fin k)
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "V" => (Fin k×Fin k→ℝ)

def crossoverCompactGaussianStepLog (t : ℝ) (x : V) : M :=
  ginibreHermitianCoordinateMap k (crossoverCompactHeatCoordinates t x)

theorem continuous_crossoverCompactGaussianStepLog (t : ℝ) :
    Continuous (crossoverCompactGaussianStepLog (k:=k) t) :=
  (ginibreHermitianCoordinateMap k).continuous.comp (continuous_crossoverCompactHeatCoordinates t)

theorem exists_crossoverCompactHeatLog_eq_gaussianStepLog (k : ℕ)
    {ζ : ComplexUnitary (Fin k)→Matrix (Fin k) (Fin k) ℂ} {ε : ℝ} (hε : 0<ε)
    (hζ : ∀ u,ginibreAngularStepEnergy u<ε → ζ u=ginibreHermitianLogNear u.val) :
    ∃ ρ>0,∀ t : ℝ,∀ x : Fin k×Fin k→ℝ,
      ‖crossoverCompactGaussianStepLog t x‖≤ρ →
      ζ (ginibreHermitianCoordinateExp (crossoverCompactHeatCoordinates t x))=
        crossoverCompactGaussianStepLog t x := by
  obtain ⟨r,hr,hLog⟩ := Metric.eventually_nhds_iff_ball.mp
    (eventually_ginibreMatrixLogNear_exp (k:=k))
  let K := (k:ℝ)+1
  let ρ := min (r/2) (Real.sqrt ε/(2*K))
  have hK : 0<K := by unfold K; positivity
  have hρ : 0<ρ := lt_min (half_pos hr) (div_pos (Real.sqrt_pos.mpr hε) (by positivity))
  refine ⟨ρ,hρ,fun t x hx ↦ ?_⟩
  let X := crossoverCompactGaussianStepLog t x
  let u := ginibreHermitianCoordinateExp (crossoverCompactHeatCoordinates t x)
  have hX : X.IsHermitian := by
    rw [show X=ginibreHermitianCoordinateMap k _ from rfl,ginibreHermitianCoordinateMap_apply]
    exact isHermitian_ginibreHermitianRealCoordinates _
  have hu : u.val=ginibreMatrixExponential (Complex.I • X) := by
    rw [ginibreHermitianCoordinateExp_val,ginibreCoordinateImaginaryMatrix_apply]
    rfl
  have hN : ‖Complex.I • X‖=‖X‖ := by rw [norm_smul,Complex.norm_I,one_mul]
  have hB : Complex.I • X ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball,dist_zero_right,hN]
    exact (hx.trans (min_le_left _ _)).trans_lt (half_lt_self hr)
  have hEnergy : ginibreAngularStepEnergy u<ε := by
    have h := ginibreAngularStepEnergy_hermitian_exponential_le X hX u hu
    refine h.trans_lt ((ginibreHilbertSchmidtSq_le_operator X).trans_lt ?_)
    have hN' : (k:ℝ)*‖X‖≤Real.sqrt ε/2 := by
      calc
        _ ≤ K*‖X‖ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
        _ ≤ K*(Real.sqrt ε/(2*K)) :=
          mul_le_mul_of_nonneg_left (hx.trans (min_le_right _ _)) hK.le
        _ = _ := by field_simp [hK.ne']
    have hS := pow_le_pow_left₀ (show 0≤(k:ℝ)*‖X‖ by positivity) hN' 2
    rw [mul_pow,div_pow,Real.sq_sqrt hε.le] at hS
    exact hS.trans_lt (by linarith)
  change ζ u=X
  rw [hζ u hEnergy,ginibreHermitianLogNear,hu,hLog _ hB,smul_smul,
    neg_mul,Complex.I_mul_I,neg_neg,one_smul]

private theorem measure_ge_norm_le_of_eLpNorm {X N : Type*} [MeasurableSpace X] [NormedAddCommGroup N]
    (μ : Measure X) (f : X→N) (m : ℕ) (hm : 0<m) {B R : ℝ}
    (hB : 0≤B) (hR : 0<R) (hLp : eLpNorm f (m:ℝ≥0∞) μ≤ENNReal.ofReal B) :
    μ {x | R≤‖f x‖}≤ENNReal.ofReal ((B/R)^m) := by
  have hmeas : {x | R≤‖f x‖}={x | ENNReal.ofReal R≤‖f x‖ₑ} := by
    ext x
    rw [mem_ofPred_eq,mem_ofPred_eq,← ofReal_norm,ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)]
  rw [hmeas]
  have h := meas_ge_le_mul_pow_eLpNorm_enorm μ
    (p := (m:ℝ≥0∞)) (f := f) (by exact_mod_cast hm.ne') (ENNReal.natCast_ne_top _)
    (ENNReal.ofReal_ne_zero_iff.mpr hR) (fun h ↦ (ENNReal.ofReal_ne_top h).elim)
  simp only [ENNReal.toReal_natCast,ENNReal.rpow_natCast] at h
  refine h.trans ((mul_le_mul' le_rfl (pow_le_pow_left' hLp m)).trans_eq ?_)
  rw [← ENNReal.ofReal_inv_of_pos hR,← ENNReal.ofReal_pow (inv_nonneg.mpr hR.le),
    ← ENNReal.ofReal_pow hB,← ENNReal.ofReal_mul (by positivity),← mul_pow,mul_comm,
    ← div_eq_mul_inv]

theorem measure_crossoverCompactHeatLog_norm_far_le {ζ : G→M} (m : ℕ) (hm : 0<m)
    {C t R : ℝ} (hC : 0≤C) (hR : 0<R)
    (hLp : eLpNorm ζ (m:ℝ≥0∞) ((complexUnitaryHaar (Fin k)).withDensity
      (ginibreSpectralHeatKernel k t))≤ENNReal.ofReal (C*Real.sqrt t)) :
    ((complexUnitaryHaar (Fin k)).withDensity (ginibreSpectralHeatKernel k t))
        {u | R≤‖ζ u‖}≤ENNReal.ofReal ((C*Real.sqrt t/R)^m) :=
  measure_ge_norm_le_of_eLpNorm _ _ m hm (mul_nonneg hC (Real.sqrt_nonneg _)) hR hLp

theorem exists_measure_crossoverCompactGaussianStepLog_norm_far_le (k m : ℕ) (hm : 0<m) :
    ∃ C>0,∀ {t R : ℝ},0<t → 0<R →
      (Measure.pi (fun _ : Fin k×Fin k ↦ gaussianReal 0 1))
        {x | R≤‖crossoverCompactGaussianStepLog t x‖}≤ENNReal.ofReal ((C*Real.sqrt t/R)^m) := by
  let I := Fin k×Fin k
  let X := I→ℝ
  let μ := Measure.pi (fun _ : I ↦ gaussianReal 0 1)
  let A (x : X) := ∑ p,|x p|
  have hA₀ (x : X) : 0≤A x := Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)
  have hL : MemLp A (m:ℝ≥0∞) μ := by
    have hP : MemLp (id : ℝ→ℝ) (m:ℝ≥0∞) (gaussianReal 0 1) := by
      exact_mod_cast (memLp_id_gaussianReal (m:ℝ≥0) (μ:=0) (v:=1))
    have h (p : I) : MemLp (fun x : X ↦ |x p|) (m:ℝ≥0∞) μ := by
      simpa only [Function.comp_def,Function.eval,id_eq,Real.norm_eq_abs] using
        (hP.comp_measurePreserving (measurePreserving_eval (fun _ : I ↦ gaussianReal 0 1) p)).norm
    simpa only [A,Finset.sum_apply] using
      memLp_finsetSum (s:=Finset.univ) (fun p _ ↦ h p)
  let C := (k:ℝ)*(eLpNorm A (m:ℝ≥0∞) μ).toReal+1
  have hC : 0<C := add_pos_of_nonneg_of_pos (by positivity) zero_lt_one
  refine ⟨C,hC,?_⟩
  intro t R ht hR
  have hM (x : X) : ‖crossoverCompactGaussianStepLog t x‖≤((k:ℝ)*Real.sqrt t)*A x := by
    change ginibreMatrixOperatorNorm (crossoverCompactGaussianStepLog t x)≤_
    refine (ginibreMatrixOperatorNorm_le_hilbertSchmidt _).trans ?_
    rw [crossoverCompactGaussianStepLog,ginibreHilbertSchmidtSq_crossoverCompactHeatCoordinates ht,
      Real.sqrt_mul ht.le]
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity : 0≤(k:ℝ)*Real.sqrt t)
    apply (Real.sqrt_le_iff).mpr
    refine ⟨hA₀ x,?_⟩
    calc
      _ ≤ ∑ p,|x p| * A x := by
        apply Finset.sum_le_sum
        intro p _
        rw [← sq_abs,pow_two]
        exact mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun q _ ↦ abs_nonneg (x q)) (Finset.mem_univ p)) (abs_nonneg _)
      _ = (A x)^2 := by rw [← Finset.sum_mul,pow_two]
  have hGauss : eLpNorm (crossoverCompactGaussianStepLog (k:=k) t) (m:ℝ≥0∞) μ≤
      ENNReal.ofReal (C*Real.sqrt t) := by
    let : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin k) (Fin k) ℂ) :=
      inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin k→Fin k→ℂ))
    let : SecondCountableTopology (Matrix (Fin k) (Fin k) ℂ) :=
      inferInstanceAs (SecondCountableTopology (Fin k→Fin k→ℂ))
    have hAEm : AEStronglyMeasurable (crossoverCompactGaussianStepLog (k:=k) t) μ :=
      (continuous_crossoverCompactGaussianStepLog t).aestronglyMeasurable
    refine (eLpNorm_mono_ae_real hAEm (ae_of_all _ hM)).trans ?_
    let K := (k:ℝ)*Real.sqrt t
    have hK : 0≤K := by unfold K; positivity
    change eLpNorm (K • A) (m:ℝ≥0∞) μ ≤_
    rw [eLpNorm_const_smul,← ofReal_norm,Real.norm_of_nonneg hK,
      ← ENNReal.ofReal_toReal hL.eLpNorm_lt_top.ne,← ENNReal.ofReal_mul hK]
    apply ENNReal.ofReal_le_ofReal
    change (k:ℝ)*Real.sqrt t*(eLpNorm A (m:ℝ≥0∞) μ).toReal≤C*Real.sqrt t
    unfold C
    nlinarith only [Real.sqrt_nonneg t]
  exact measure_ge_norm_le_of_eLpNorm μ _ m hm (mul_nonneg hC.le (Real.sqrt_nonneg _)) hR hGauss

end NHBandPoisson
