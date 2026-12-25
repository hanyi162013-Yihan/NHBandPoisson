module

public import NHBandPoisson.CrossoverFreeShearLinearVariance

/-! Distinct real shear coordinates in one unrestricted row are
independent cyclic fields. Their product has a summable covariance. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ComplexOrder

namespace NHBandPoisson

variable {k n : ℕ}
local notation "I" => Fin k × Fin 2
local notation "J" => Fin (n + 1)
local notation "Z" => EuclideanSpace ℝ (((Fin n × Fin k) ⊕ Fin k) × Fin 2)
local notation "P" => EuclideanSpace ℝ J

theorem map_crossoverUnrestrictedShearComponentPair
    {q δ W : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hBulk : q ≤ 1 - δ) (hW : 0 < W)
    (b c : I) (hbc : b ≠ c) :
    let μ := gaussianProperComplex (ginibreFrameReindexedRowCovariance (k := k)
      (ginibreCyclicComplexRowCovariance n q W))
    let F (j : I) (z : Z) := crossoverUnrestrictedShearComponents z j
    μ.map (fun z ↦ (F b z, F c z)) = (μ.map (F b)).prod (μ.map (F c)) := by
  intro μ F
  let T := crossoverUnrestrictedShearComponents (k := k) (n := n)
  let ν := quadraticRingReferenceGaussian q (2 * W) (n + 1)
  let π := Measure.pi (fun _ : I ↦ ν)
  let R (x : I → P) := (x b, x c)
  let _ : IsProbabilityMeasure ν := by unfold ν quadraticRingReferenceGaussian; infer_instance
  have hT : Measurable T := (continuous_crossoverUnrestrictedShearComponents k n).measurable
  have hR : Measurable R := (measurable_pi_apply b).prodMk (measurable_pi_apply c)
  have hMap : μ.map T = π := map_crossoverUnrestrictedShearComponents_eq_pi hq hδ hBulk hW k n
  have hInd : iIndepFun (fun (j : I) (x : I → P) ↦ x j) π :=
    iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  have he (j : I) : MeasurePreserving (Function.eval j) π ν :=
    measurePreserving_eval (fun _ : I ↦ ν) j
  have hProd : π.map R = ν.prod ν := by
    have h := (hInd.indepFun hbc).map_prod_eq_prod_map_map (he b).measurable.aemeasurable
      (he c).measurable.aemeasurable
    change π.map R = (π.map (Function.eval b)).prod (π.map (Function.eval c)) at h
    simpa only [(he b).map_eq, (he c).map_eq] using h
  change μ.map (R ∘ T) = _
  rw [← Measure.map_map hR hT, hMap, hProd]
  have hF (j : I) : μ.map (F j) = ν := by
    change μ.map (Function.eval j ∘ T) = ν
    rw [← Measure.map_map (he j).measurable hT, hMap, (he j).map_eq]
  rw [hF b, hF c]

set_option maxHeartbeats 5500000 in
theorem integral_sq_crossoverFreeShearProductForm_le
    {q δ W : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1 - δ)
    (hn : 1 ≤ n) (hW : 0 < W) (b c : I) (hbc : b ≠ c)
    (e f : Equiv.Perm J) (u : J → ℝ) :
    let μ := gaussianProperComplex (ginibreFrameReindexedRowCovariance (k := k)
      (ginibreCyclicComplexRowCovariance n q W))
    let F (z : Z) := ∑ i, u i * ((Real.sqrt W * crossoverUnrestrictedShearComponents z b (e i)) *
      (Real.sqrt W * crossoverUnrestrictedShearComponents z c (f i)))
    MemLp F 2 μ ∧
      (∫ z, (F z) ^ 2 ∂μ) ≤ ((12 / δ ^ 2) ^ 2 / 2) ^ 2 * ∑ i, (u i) ^ 2 := by
  intro μ F
  let T := crossoverUnrestrictedShearComponents (k := k) (n := n)
  let A (z : Z) := T z b
  let B (z : Z) := T z c
  let p (z : Z) := (A z, B z)
  let r (z : Z × Z) := (A z.1, B z.2)
  let X (i : J) (z : Z) := Real.sqrt W * A z (e i)
  let Y (i : J) (z : Z) := Real.sqrt W * B z (f i)
  let H (v : P × P) := ∑ i, u i * ((Real.sqrt W * v.1 (e i)) * (Real.sqrt W * v.2 (f i)))
  let L (z : Z × Z) := ∑ i, u i * (X i z.1 * Y i z.2)
  let V : ℝ := (12 / δ ^ 2) ^ 2 / 2
  let _ : IsProbabilityMeasure μ := by unfold μ gaussianProperComplex; infer_instance
  have hT := (continuous_crossoverUnrestrictedShearComponents k n).measurable
  have hA : Measurable A := (measurable_pi_apply b).comp hT
  have hB : Measurable B := (measurable_pi_apply c).comp hT
  have hp : Measurable p := hA.prodMk hB
  have hr : Measurable r := (hA.comp measurable_fst).prodMk (hB.comp measurable_snd)
  have hH : Continuous H := by
    unfold H
    have h (i : J) : Continuous (fun z : P ↦ z i) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : J ↦ ℝ) i).continuous
    exact continuous_finsetSum _ fun i _ ↦ (((h (e i)).comp continuous_fst).const_mul _ |>.mul
      (((h (f i)).comp continuous_snd).const_mul _)).const_mul _
  have hmap : μ.map p = (μ.prod μ).map r := by
    rw [show μ.map p = (μ.map A).prod (μ.map B) from
      map_crossoverUnrestrictedShearComponentPair hq hδ hBulk hW b c hbc,
      Measure.map_prod_map μ μ hA hB]
    rfl
  have hX (i : J) : MemLp (X i) 2 μ :=
    memLp_standardized_crossoverUnrestrictedShearComponent q W b (e i)
  have hY (i : J) : MemLp (Y i) 2 μ :=
    memLp_standardized_crossoverUnrestrictedShearComponent q W c (f i)
  have hL : MemLp L 2 (μ.prod μ) := by
    apply memLp_finsetSum
    exact fun i _ ↦ (memLp_two_crossover_prod_mul (hX i) (hY i)).const_mul _
  have hRowX (i : J) : (∑ j, |∫ z, X i z * X j z ∂μ|) ≤ V :=
    sum_abs_integral_mul_crossoverUnrestrictedShearComponent_le hq hδ hδ' hBulk hn hW b e i
  have hRowY (i : J) : (∑ j, |∫ z, Y i z * Y j z ∂μ|) ≤ V :=
    sum_abs_integral_mul_crossoverUnrestrictedShearComponent_le hq hδ hδ' hBulk hn hW c f i
  constructor
  · change MemLp (H ∘ p) 2 μ
    apply (memLp_map_measure_iff hH.aestronglyMeasurable hp.aemeasurable).mp
    rw [hmap]
    exact (memLp_map_measure_iff hH.aestronglyMeasurable hr.aemeasurable).mpr hL
  · change (∫ z, (H (p z)) ^ 2 ∂μ) ≤ _
    have hSq : Continuous (fun v : P × P ↦ (H v) ^ 2) := hH.pow 2
    have hpI : (∫ z, (H (p z)) ^ 2 ∂μ) = ∫ v, (H v) ^ 2 ∂μ.map p :=
      (integral_map_of_stronglyMeasurable hp hSq.stronglyMeasurable).symm
    have hrI : (∫ v, (H v) ^ 2 ∂(μ.prod μ).map r) = ∫ z, (L z) ^ 2 ∂μ.prod μ :=
      integral_map_of_stronglyMeasurable hr hSq.stronglyMeasurable
    rw [hpI, hmap, hrI]
    change (∫ z, (L z) ^ 2 ∂μ.prod μ) ≤ V ^ 2 * ∑ i, (u i) ^ 2
    rw [pow_two]
    apply integral_sq_crossoverRegressionProduct_le μ μ X Y hX hY (by dsimp [V]; positivity) u hRowX
    intro i j
    exact (Finset.single_le_sum (f := fun t : J ↦ |∫ z, Y i z * Y t z ∂μ|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans (hRowY i)

end NHBandPoisson
