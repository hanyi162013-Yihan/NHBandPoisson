module

public import NHBandPoisson.LinearFunctionalGaussianSplit
public import NHBandPoisson.CriticalRingEigenlineLogEdgeVector

/-! A finite family of scaled linear readouts has a Gaussian limit
when the splits for individual readouts approach Gaussian products
and the associated direction covariances converge. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix NNReal Topology

namespace NHBandPoisson

variable {ι : Type*} [Fintype ι]

local notation "E" => EuclideanSpace ℝ ι

def ringScaledLinearFunctionalVector {L : ℕ} (c : ℝ)
    (F : ι → RingIncrements L →L[ℝ] ℝ) (y : RingIncrements L) : E :=
  WithLp.toLp 2 (fun i ↦ c*F i y)

omit [Fintype ι] in
theorem continuous_ringScaledLinearFunctionalVector {L : ℕ} (c : ℝ)
    (F : ι → RingIncrements L →L[ℝ] ℝ) :
    Continuous (ringScaledLinearFunctionalVector c F) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ (F i).continuous.const_mul c)

set_option maxHeartbeats 12500000 in
theorem tendsto_multivariateGaussian_of_ringLinearFunctionalProducts [DecidableEq ι]
    (L : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ n, 0 < c n)
    (I : ∀ n, ProbabilityMeasure (RingIncrements (L n)))
    (D : ∀ n, ι → RingIncrements (L n) →L[ℝ] ℝ)
    (v : ι → ∀ n, RingIncrements (L n)) (hV : ∀ i n, 0 < D n i (v i n))
    (σ : ℝ) (hσ : 0 < σ) (S : Matrix ι ι ℝ) (hS : S.PosSemidef)
    (hDiag : ∀ i, S i i = σ)
    (hCov : ∀ i b, Tendsto (fun n ↦ D n b (v i n)) atTop (𝓝 (S i b)))
    (hTV : ∀ i, Tendsto (fun n ↦
      let T := linearFunctionalSplit (D n i) (v i n) (hV i n).ne' (c n) (hc n).ne'
      let μ := (I n : Measure (RingIncrements (L n))).map T
      tvDist μ ((gaussianReal 0 σ.toNNReal).prod (μ.map Prod.snd))) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (I n).map (ringScaledLinearFunctionalVector (c n) (D n)))
      atTop (𝓝 (centeredMultivariateGaussianProbability S)) := by
  let X (n : ℕ) := ringScaledLinearFunctionalVector (c n) (D n)
  let P (n : ℕ) := (I n).map (X n)
  let J (i : ι) (n : ℕ) := ↥(D n i).ker
  let T (i : ι) (n : ℕ) := linearFunctionalSplit (D n i) (v i n) (hV i n).ne' (c n) (hc n).ne'
  let N (i : ι) (n : ℕ) := ((I n).map (T i n)).map Prod.snd
  let a (i : ι) (n : ℕ) (b : ι) := D n b (v i n)/D n i (v i n)
  let Z (n : ℕ) (i : ι) (y : J i n) := X n y.val
  let R (i : ι) (n : ℕ) := (N i n).map (Z n i)
  have hσ' : (σ.toNNReal : ℝ) = σ := Real.coe_toNNReal _ hσ.le
  have hZ (i : ι) (n : ℕ) : Measurable (Z n i) :=
    (continuous_ringScaledLinearFunctionalVector _ _).measurable.comp measurable_subtype_coe
  have hV₀ : 0 < σ.toNNReal := by
    have h : 0 < (σ.toNNReal : ℝ) := hσ'.symm ▸ hσ
    exact_mod_cast h
  change Tendsto P atTop (𝓝 (⟨multivariateGaussian 0 S,inferInstance⟩ : ProbabilityMeasure E))
  apply tendsto_multivariateGaussian_of_coordinateResamples P σ.toNNReal hV₀
    S hS (fun i ↦ (hDiag i).trans hσ'.symm) a R
  · intro i b
    rw [hσ']
    exact (hCov i b).div (hDiag i ▸ hCov i i) hσ.ne'
  · intro i n
    exact div_self (hV i n).ne'
  · intro i n
    change ∀ᵐ x ∂(N i n : Measure (J i n)).map (Z n i), x i = 0
    rw [ae_map_iff (hZ i n).aemeasurable (measurableSet_eq_fun
      (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).measurable measurable_const)]
    exact ae_of_all _ fun y ↦ by
      change c n*D n i y.val = 0
      rw [show D n i y.val = 0 from y.property,mul_zero]
  · intro i
    have hTV' := hTV i
    refine squeeze_zero (fun _ ↦ tvDist_nonneg) (fun n ↦ ?_) hTV'
    let F (p : ℝ × J i n) := X n ((T i n).symm p)
    let B (p : ℝ × E) := p.1 • WithLp.toLp 2 (a i n)+p.2
    let B₀ : ℝ × J i n → ℝ × E := Prod.map id (Z n i)
    have hX : Measurable (X n) := (continuous_ringScaledLinearFunctionalVector _ _).measurable
    have hT : Measurable (T i n) := (T i n).continuous.measurable
    have hF : Measurable F := hX.comp (T i n).symm.continuous.measurable
    have hB : Measurable B := ((continuous_fst.smul continuous_const).add continuous_snd).measurable
    have hD : Measurable B₀ := measurable_id.prodMap (hZ i n)
    have hEq : F = B ∘ B₀ := by
      funext p
      ext b
      change c n*D n b ((T i n).symm p) = p.1*a i n b+c n*D n b p.2.val
      rw [show (T i n).symm p = p.2.val+(p.1/(c n*D n i (v i n))) • v i n from
        linearFunctionalSplit_symm_apply _ _ _ _ _ _,map_add,map_smul,smul_eq_mul]
      dsimp [a]
      field_simp [(hc n).ne',(hV i n).ne']
      ring
    have hP : ((I n : Measure (RingIncrements (L n))).map (T i n)).map F = (P n : Measure E) := by
      rw [Measure.map_map hF hT]
      congr 1
      funext y
      exact congrArg (X n) ((T i n).symm_apply_apply y)
    let γ := gaussianReal 0 σ.toNNReal
    have hQ : (γ.prod (N i n : Measure (J i n))).map F =
        (gaussianCoordinateResample σ.toNNReal (a i n) (R i n) : Measure E) := by
      rw [hEq,← Measure.map_map hB hD]
      change ((γ.prod (N i n : Measure (J i n))).map B₀).map B =
        (γ.prod ((N i n : Measure (J i n)).map (Z n i))).map B
      rw [← Measure.map_prod_map γ (N i n : Measure (J i n)) measurable_id (hZ i n),
        Measure.map_id]
    have hMap := tvDist_map_le_of_measurable (↑((I n).map (T i n)) : Measure (ℝ × J i n))
      (γ.prod (N i n : Measure (J i n))) hF
    change tvDist (((I n : Measure (RingIncrements (L n))).map (T i n)).map F)
      ((γ.prod (N i n : Measure (J i n))).map F) ≤ _ at hMap
    rwa [hP,hQ] at hMap

end NHBandPoisson
