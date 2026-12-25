module

public import NHBandPoisson.ComplexGaussianProjectionRowsLaw
public import NHBandPoisson.PolarRowFactorConcentration
public import NHBandPoisson.ContinuousObservationSlutsky

/-! Fixed distinct Haar rows give jointly Gaussian projections in the
growing-width limit, with the full direction covariance in each row. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory TopologicalSpace
open scoped Matrix Matrix.Norms.L2Operator Topology ComplexConjugate

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I R : Type*} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]

theorem complexProjectionRows_eq_matrixMul {J : Type*} [Fintype J]
    (a : I → J → ℂ) (z : Matrix R J ℂ) :
    complexProjectionRows a z = z * Matrix.of (fun k i ↦ conj (a i k)) := by
  ext r i
  simp only [complexProjectionRows, complexProjectionFamily, Matrix.mul_apply, Matrix.of_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

theorem complexProjectionRows_mul_left {J : Type*} [Fintype J]
    (a : I → J → ℂ) (A : Matrix R R ℂ) (z : Matrix R J ℂ) :
    complexProjectionRows a (A * z) = A * complexProjectionRows a z := by
  simp only [complexProjectionRows_eq_matrixMul, Matrix.mul_assoc]

def scaledHaarProjectionRows {W : ℕ} (a : I → Fin W → ℂ) (e : R ↪ Fin W)
    (U : ComplexUnitary (Fin W)) : Matrix R I ℂ :=
  complexProjectionRows a ((Real.sqrt (W : ℝ) : ℂ) • unitaryRowFrame e U)

theorem continuous_scaledHaarProjectionRows_joint {W : ℕ} (e : R ↪ Fin W) :
    Continuous (fun p : (I → Fin W → ℂ) × ComplexUnitary (Fin W) ↦ scaledHaarProjectionRows p.1 e p.2) := by
  let G (p : (I → Fin W → ℂ) × ComplexUnitary (Fin W)) :=
    (p.1, (Real.sqrt (W : ℝ) : ℂ) • unitaryRowFrame e p.2)
  have hG : Continuous G := continuous_fst.prodMk (((continuous_const (y := (Real.sqrt (W : ℝ) : ℂ))).smul
    (continuous_unitaryRowFrame e)).comp continuous_snd)
  exact continuous_complexProjectionRows_joint.comp hG

theorem map_scaledHaarProjectionRows_eq_gaussianFactor {W : ℕ} (hW : 0 < W)
    (a : I → Fin W → ℂ) (e : R ↪ Fin W) :
    (complexUnitaryHaar (Fin W)).map (scaledHaarProjectionRows a e) =
      (circularGaussianRowArrayLaw R (Fin W) (1 / 2)).map
        (fun z ↦ inverseSqrtComplexRowGramAverage z * complexProjectionRows a z) := by
  let S (z : Matrix R (Fin W) ℂ) := complexProjectionRows a z
  let H (U : ComplexUnitary (Fin W)) := (Real.sqrt (W : ℝ) : ℂ) • unitaryRowFrame e U
  let F (z : Matrix R (Fin W) ℂ) := inverseSqrtComplexRowGramAverage z * z
  have hS : Measurable S := continuous_complexProjectionRows_joint.measurable.comp
    (measurable_const.prodMk measurable_id)
  have hH : Measurable H := ((continuous_const (y := (Real.sqrt (W : ℝ) : ℂ))).smul
    (continuous_unitaryRowFrame e)).measurable
  have hMul : Continuous (fun p : Matrix R R ℂ × Matrix R (Fin W) ℂ ↦ p.1 * p.2) :=
    continuous_fst.matrix_mul continuous_snd
  have hF : Measurable F := hMul.measurable.comp
    ((measurable_inverseSqrtComplexRowGramAverage W).prodMk measurable_id)
  change (complexUnitaryHaar (Fin W)).map (S ∘ H) = _
  rw [← Measure.map_map hS hH, map_scaled_haarRowFrame_eq_gaussianFactor hW e,
    show (fun z : Matrix R (Fin W) ℂ ↦ inverseSqrtComplexRowGramAverage z * z) = F from rfl,
    Measure.map_map hS hF]
  congr 1
  funext z
  exact complexProjectionRows_mul_left a _ z

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [PseudoMetrizableSpace X]

set_option maxHeartbeats 7000000 in
theorem tendsto_scaledHaarProjectionRows_with_geometry
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (W : ℕ → ℕ) (hW : Tendsto W atTop atTop) (hPos : ∀ n, 0 < W n)
    (e : ∀ n, R ↪ Fin (W n))
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {g : ∀ n, Ω n → X} (hg : ∀ n, Measurable (g n))
    {a : ∀ n, Ω n → I → Fin (W n) → ℂ} (ha : ∀ n, Measurable (a n))
    {Q : ProbabilityMeasure (X × GaussianCovarianceCone (I × Fin 2))}
    (hQ : Tendsto (fun n ↦ observationLaw (μ n) ((hg n).prodMk
      ((continuous_complexProjectionCovarianceCone (1 / 2)).measurable.comp (ha n)))) atTop (𝓝 Q)) :
    Tendsto (fun n ↦ observationLaw ((μ n).prod (complexUnitaryHaar (Fin (W n))))
      (((hg n).comp measurable_fst).prodMk ((continuous_scaledHaarProjectionRows_joint (e n)).measurable.comp
        (((ha n).comp measurable_fst).prodMk measurable_snd))))
      atTop (𝓝 (gaussianComplexProjectionRowsWithGeometryLaw (R := R) Q)) := by
  let V n := Matrix R (Fin (W n)) ℂ
  let Z := Matrix R R ℂ
  let γ n : Measure (V n) := circularGaussianRowArrayLaw R (Fin (W n)) (1 / 2)
  let ν n : Measure (Ω n × V n) := (μ n).prod (γ n)
  let : ∀ n, IsProbabilityMeasure (γ n) := fun n ↦ inferInstanceAs
    (IsProbabilityMeasure (circularGaussianRowArrayLaw R (Fin (W n)) (1 / 2)))
  let : ∀ n, IsProbabilityMeasure (ν n) := fun n ↦ inferInstanceAs
    (IsProbabilityMeasure ((μ n).prod (γ n)))
  let F n (p : Ω n × V n) := (g n p.1, complexProjectionRows (a n p.1) p.2)
  let D n (p : Ω n × V n) := inverseSqrtComplexRowGramAverage p.2
  have hF n : Measurable (F n) := ((hg n).comp measurable_fst).prodMk
    (continuous_complexProjectionRows_joint.measurable.comp (((ha n).comp measurable_fst).prodMk measurable_snd))
  have hD n : Measurable (D n) := (measurable_inverseSqrtComplexRowGramAverage _).comp measurable_snd
  have hRaw : Tendsto (fun n ↦ observationLaw (ν n) (hF n)) atTop
      (𝓝 (gaussianComplexProjectionRowsWithGeometryLaw (R := R) Q)) :=
    (continuous_gaussianComplexProjectionRowsWithGeometryLaw.continuousAt.tendsto.comp hQ).congr fun n ↦
      (observationLaw_complexProjectionRows_eq_gaussianComplexProjectionRowsWithGeometryLaw
        (μ n) (1 / 2) (hg n) (ha n)).symm
  have hClose (B : Set Z) (hB : B ∈ 𝓝 (1 : Z)) :
      Tendsto (fun n ↦ (ν n).real {p | D n p ∉ B}) atTop (𝓝 0) := by
    obtain ⟨A, hSub, hOpen, hOne⟩ := mem_nhds_iff.mp hB
    have hFine : Tendsto (fun n ↦ (ν n).real {p | D n p ∉ A}) atTop (𝓝 0) := by
      have h := (tendsto_measureReal_inverseSqrtComplexRowGramAverage_outside_nhds
        (hOpen.mem_nhds hOne)).comp hW
      refine h.congr fun n ↦ ?_
      let C : Set (V n) := {z | inverseSqrtComplexRowGramAverage z ∉ A}
      have hC : MeasurableSet C :=
        (measurable_inverseSqrtComplexRowGramAverage _ hOpen.measurableSet).compl
      change (γ n).real C = (ν n).real (Prod.snd ⁻¹' C)
      rw [← map_measureReal_apply measurable_snd hC, (measurePreserving_snd (μ := μ n) (ν := γ n)).map_eq]
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (Eventually.of_forall fun _ ↦ measureReal_mono fun _ hp hA ↦ hp (hSub hA)) hFine
  let T (p : (X × Matrix R I ℂ) × Z) := (p.1.1, p.2 * p.1.2)
  have hT : Continuous T := (continuous_fst.comp continuous_fst).prodMk
    (continuous_snd.matrix_mul (continuous_snd.comp continuous_fst))
  have h := tendsto_continuousObservation_of_concentrating_second ν hF hD (1 : Z) hRaw hClose hT
    (fun y ↦ Prod.ext rfl (Matrix.one_mul y.2))
  refine h.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  let G (p : Ω n × V n) := (T (F n p, D n p)).2
  let H (p : Ω n × ComplexUnitary (Fin (W n))) := scaledHaarProjectionRows (a n p.1) (e n) p.2
  have hG : Measurable G := measurable_snd.comp (hT.measurable.comp ((hF n).prodMk (hD n)))
  have hH : Measurable H := (continuous_scaledHaarProjectionRows_joint (e n)).measurable.comp
    (((ha n).comp measurable_fst).prodMk measurable_snd)
  exact map_prod_of_matching_fibre_laws (μ n) (γ n) (complexUnitaryHaar (Fin (W n)))
    (hg n) hG hH (ae_of_all _ fun x ↦ (map_scaledHaarProjectionRows_eq_gaussianFactor
      (hPos n) (a n x) (e n)).symm)

end NHBandPoisson
