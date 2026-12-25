module

public import NHBandPoisson.CrossoverConeIsotropicApproximationCriterion
public import NHBandPoisson.CriticalRingEigenlineCoordinateLimit

/-! Large Euler coordinates can be clipped before multiplying the
actual free factors on a uniform mesh, with vanishing total variation error. -/

@[expose] public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix.Norms.Elementwise Topology

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "E[" k "]" => EuclideanSpace ℝ (GinibreHermitianComponent k)

theorem tvDist_map_same_source_le_of_eqOn {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsFiniteMeasure μ] {f g : X → Y} (hf : Measurable f) (hg : Measurable g)
    (S : Set X) (hS : EqOn f g S) :
    tvDist (μ.map f) (μ.map g) ≤ 2 * μ.real Sᶜ := by
  have hB (B : Set Y) : μ.real (f ⁻¹' B) ≤ μ.real (g ⁻¹' B) + μ.real Sᶜ := by
    have hSub : f ⁻¹' B ⊆ g ⁻¹' B ∪ Sᶜ := by
      intro x hx
      by_cases h : x ∈ S
      · apply Or.inl
        change g x ∈ B
        rwa [← hS h]
      · exact Or.inr h
    change (μ (f ⁻¹' B)).toReal ≤ (μ (g ⁻¹' B)).toReal + (μ Sᶜ).toReal
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,measure_ne_top _ _⟩)
      ((measure_mono hSub).trans (measure_union_le _ _))
  have hC (B : Set Y) : μ.real (g ⁻¹' B) ≤ μ.real (f ⁻¹' B) + μ.real Sᶜ := by
    have hSub : g ⁻¹' B ⊆ f ⁻¹' B ∪ Sᶜ := by
      intro x hx
      by_cases h : x ∈ S
      · apply Or.inl
        change f x ∈ B
        rwa [hS h]
      · exact Or.inr h
    change (μ (g ⁻¹' B)).toReal ≤ (μ (f ⁻¹' B)).toReal + (μ Sᶜ).toReal
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,measure_ne_top _ _⟩)
      ((measure_mono hSub).trans (measure_union_le _ _))
  obtain ⟨B,hH⟩ := exists_isHahnDecomposition (μ.map f) (μ.map g)
  rw [hH.tvDist_eq,map_measureReal_apply hf hH.measurableSet,map_measureReal_apply hg hH.measurableSet,
    map_measureReal_apply hf hH.measurableSet.compl,map_measureReal_apply hg hH.measurableSet.compl]
  linarith only [hB Bᶜ,hC B]

local instance (k : ℕ) : MeasurableMul₂ M[k] := ⟨measurable_crossoverConeMatrixProduct k⟩

theorem tvDist_crossoverConeFactorProductLaw_le {k : ℕ} (P Q : ProbabilityMeasure M[k]) (n : ℕ) :
    tvDist (crossoverConeFactorProductLaw P n : Measure M[k]) (crossoverConeFactorProductLaw Q n : Measure M[k])
      ≤ n * tvDist (P : Measure M[k]) Q := by
  induction n with
  | zero => simp [crossoverConeFactorProductLaw]
  | succ n ih =>
    let A := (crossoverConeFactorProductLaw P n : Measure M[k])
    let B := (crossoverConeFactorProductLaw Q n : Measure M[k])
    let f (p : M[k] × M[k]) := p.1*p.2
    have hf : Measurable f := measurable_crossoverConeMatrixProduct k
    change tvDist ((A.prod (P : Measure M[k])).map f) ((B.prod (Q : Measure M[k])).map f) ≤ _
    apply (tvDist_map_le_of_measurable _ _ hf).trans
    calc
      _ ≤ tvDist (A.prod (P : Measure M[k])) (B.prod (P : Measure M[k])) +
          tvDist (B.prod (P : Measure M[k])) (B.prod (Q : Measure M[k])) := tvDist_triangle _ _ _
      _ = tvDist A B + tvDist (P : Measure M[k]) Q := by
        rw [tvDist_prod_right_eq_of_probability,tvDist_prod_left_eq_of_probability]
      _ ≤ _ := by
        push_cast
        linarith only [ih]

private theorem measureReal_norm_gt_le_div_fourth {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (μ : Measure E) [IsFiniteMeasure μ]
    (hM : Integrable (fun u : E ↦ ‖u‖^4) μ) {r : ℝ} (hr : 0 < r) :
    μ.real {u : E | r < ‖u‖} ≤ (∫ u, ‖u‖^4 ∂μ)/r^4 := by
  let f (u : E) := ENNReal.ofReal (‖u‖^4)
  let c := ENNReal.ofReal (r^4)
  have hF : Measurable f := (continuous_norm.pow 4).measurable.ennreal_ofReal
  have hSub : {u : E | r < ‖u‖} ⊆ {u | c ≤ f u} := by
    intro u hu
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hr.le hu.le 4)
  have hLe := (mul_le_mul_of_nonneg_left (measure_mono (μ := μ) hSub) (show 0 ≤ c from zero_le)).trans
    (mul_meas_ge_le_lintegral hF c)
  have hI : (∫⁻ u, f u ∂μ) = ENNReal.ofReal (∫ u, ‖u‖^4 ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal hM (ae_of_all _ fun _ ↦ by positivity)).symm
  rw [hI] at hLe
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hLe
  have hMean : 0 ≤ ∫ u : E, ‖u‖^4 ∂μ := integral_nonneg fun _ ↦ by positivity
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hMean] at h
  change c.toReal * μ.real {u : E | r < ‖u‖} ≤ _ at h
  rw [show c.toReal = r^4 from ENNReal.toReal_ofReal (by positivity)] at h
  rw [le_div_iff₀ (pow_pos hr _)]
  simpa only [mul_comm] using h

def crossoverFreeWeylClippedFactorLaw (k : ℕ) (t r : ℝ) : ProbabilityMeasure M[k+1] :=
  (crossoverFreeWeylEulerCoordinateLaw t k).map (fun u : E[k+1] ↦
    if ‖u‖ ≤ r then crossoverCholeskyGaussianIncrement (WithLp.ofLp u) else 1)

set_option maxHeartbeats 2600000 in
theorem exists_tvDist_crossoverFreeWeylClippedFactorLaw_le (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {t : ℝ} (ht : 0 < t) (_ht₁ : t ≤ 1) {r : ℝ} (_hr : 0 < r),
      tvDist (crossoverFreeWeylClippedFactorLaw k t r : Measure M[k+1])
        (crossoverFreeCholeskyTerminalLaw ht (fun i ↦ ((k:ℝ)-2*i)/4) k : Measure M[k+1])
        ≤ 2*B*t^2/r^4 := by
  obtain ⟨B,hB⟩ := exists_crossoverFreeWeylNormalizedEulerCoordinateLaw_fourth_le k
  obtain ⟨_,hB₁⟩ := hB (by norm_num : (0:ℝ) < 1) (le_refl (1:ℝ))
  refine ⟨B,(integral_nonneg (fun _ ↦ by positivity)).trans hB₁,?_⟩
  intro t ht ht₁ r hr
  let μ := (crossoverFreeWeylEulerCoordinateLaw t k : Measure E[k+1])
  let ν := (crossoverFreeWeylNormalizedEulerCoordinateLaw t k : Measure E[k+1])
  let F (u : E[k+1]) := crossoverCholeskyGaussianIncrement (WithLp.ofLp u)
  let G (u : E[k+1]) := if ‖u‖ ≤ r then F u else 1
  let S := {u : E[k+1] | ‖u‖ ≤ r}
  have hF : Measurable F := continuous_ginibreFrameTriangular_allRanks.measurable.comp
    (measurable_ginibreHermitianTangentOfComponents.comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : GinibreHermitianComponent (k+1) ↦ ℝ)).continuous.measurable)
  have hS : MeasurableSet S := measurableSet_le continuous_norm.measurable measurable_const
  have hG : Measurable G := hF.piecewise hS measurable_const
  have hFG : EqOn G F S := fun u hu ↦ ite_eq_left (show ‖u‖ ≤ r from hu)
  have hLaw : (crossoverFreeCholeskyTerminalLaw ht (fun i ↦ ((k:ℝ)-2*i)/4) k : Measure M[k+1]) = μ.map F :=
    congrArg (fun ρ : ProbabilityMeasure M[k+1] ↦ (ρ : Measure M[k+1]))
      (crossoverFreeWeylEulerCoordinateLaw_map_increment ht k).symm
  rw [hLaw]
  change tvDist (μ.map G) (μ.map F) ≤ _
  apply (tvDist_map_same_source_le_of_eqOn μ hG hF S hFG).trans
  let L : E[k+1] →L[ℝ] E[k+1] := Real.sqrt t • ContinuousLinearMap.id ℝ E[k+1]
  have hL : Measurable L := L.continuous.measurable
  have hμ : μ = ν.map L := by
    unfold μ
    rw [crossoverFreeWeylEulerCoordinateLaw_eq_scaled,ProbabilityMeasure.toMeasure_map]
    rfl
  have hScale (u : E[k+1]) : ‖L u‖^4 = t^2*‖u‖^4 := by
    change ‖Real.sqrt t • u‖^4 = _
    rw [norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,
      show (Real.sqrt t)^4 = ((Real.sqrt t)^2)^2 by ring,Real.sq_sqrt ht.le]
  obtain ⟨hMem,hMoment⟩ := hB ht ht₁
  have hCont : Continuous (fun u : E[k+1] ↦ ‖u‖^4) := continuous_norm.pow 4
  have hI : Integrable (fun u : E[k+1] ↦ ‖u‖^4) ν := hMem.integrable_norm_pow (by decide)
  have hI' : Integrable (fun u : E[k+1] ↦ ‖u‖^4) μ := by
    rw [hμ,integrable_map_measure hCont.aestronglyMeasurable hL.aemeasurable]
    exact (hI.const_mul (t^2)).congr (ae_of_all _ fun u ↦ (hScale u).symm)
  have hM : (∫ u : E[k+1], ‖u‖^4 ∂μ) ≤ B*t^2 := by
    rw [hμ,integral_map hL.aemeasurable hCont.aestronglyMeasurable]
    simp_rw [hScale,integral_const_mul]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hMoment (sq_nonneg t)
  have hZ : μ.real Sᶜ ≤ B*t^2/r^4 := by
    have hEq : Sᶜ = {u : E[k+1] | r < ‖u‖} := by ext u; simp [S,not_le]
    rw [hEq]
    exact (measureReal_norm_gt_le_div_fourth μ hI' hr).trans (div_le_div_of_nonneg_right hM (by positivity))
  calc
    _ ≤ 2*(B*t^2/r^4) := mul_le_mul_of_nonneg_left hZ (by norm_num)
    _ = _ := by ring

def crossoverFreeWeylClippedFactorMeshLaw (T r : ℝ) (k n : ℕ) : ProbabilityMeasure M[k+1] :=
  (crossoverConeFactorProductLaw (crossoverFreeWeylClippedFactorLaw k (T/(n+1:ℕ)) r) (n+1)).map
    crossoverConeGramReadout

theorem exists_tvDist_crossoverFreeWeylClippedFactorMeshLaw_le (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {T r : ℝ} (hT : 0 < T) (_hr : 0 < r) (n : ℕ) (_hn : T ≤ (n+1:ℕ)),
       tvDist (crossoverFreeWeylClippedFactorMeshLaw T r k n : Measure M[k+1])
         (crossoverFreeWeylConeTerminalLaw hT k : Measure M[k+1]) ≤ (2*B*T^2/r^4)/(n+1:ℕ) := by
  obtain ⟨B,hB,h⟩ := exists_tvDist_crossoverFreeWeylClippedFactorLaw_le k
  refine ⟨B,hB,?_⟩
  intro T r hT hr n hn
  let t := T/(n+1:ℕ)
  let v (i : ℕ) := ((k:ℝ)-2*i)/4
  have hN : 0 < ((n+1:ℕ):ℝ) := by positivity
  have ht : 0 < t := div_pos hT hN
  have ht₁ : t ≤ 1 := (div_le_one₀ hN).mpr hn
  let P := crossoverFreeWeylClippedFactorLaw k t r
  let Q := crossoverFreeCholeskyTerminalLaw ht v k
  have hMesh : crossoverFreeWeylConeTerminalLaw hT k = (crossoverConeFactorProductLaw Q (n+1)).map
      crossoverConeGramReadout := crossoverFreeWeylConeTerminalLaw_eq_gram_mesh_product hT k n
  rw [hMesh]
  change tvDist ((crossoverConeFactorProductLaw P (n+1) : Measure M[k+1]).map crossoverConeGramReadout)
    ((crossoverConeFactorProductLaw Q (n+1) : Measure M[k+1]).map crossoverConeGramReadout) ≤ _
  apply (tvDist_map_le_of_measurable _ _ (measurable_crossoverConeGramReadout (k+1))).trans
  apply (tvDist_crossoverConeFactorProductLaw_le P Q (n+1)).trans
  calc
    _ ≤ ((n+1:ℕ):ℝ)*(2*B*t^2/r^4) := mul_le_mul_of_nonneg_left (h ht ht₁ hr) hN.le
    _ = _ := by
      unfold t
      field_simp

theorem tendsto_tvDist_crossoverFreeWeylClippedFactorMeshLaw {T r : ℝ} (hT : 0 < T) (hr : 0 < r)
    (k : ℕ) :
    Tendsto (fun n ↦ tvDist (crossoverFreeWeylClippedFactorMeshLaw T r k n : Measure M[k+1])
      (crossoverFreeWeylConeTerminalLaw hT k : Measure M[k+1])) atTop (𝓝 0) := by
  obtain ⟨B,_,hB⟩ := exists_tvDist_crossoverFreeWeylClippedFactorMeshLaw_le k
  have hLim := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2*B*T^2/r^4)
  simp only [mul_zero] at hLim
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ tvDist_nonneg) ?_ hLim
  have hEventually : ∀ᶠ n : ℕ in atTop, T ≤ (n:ℝ) := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop T
  filter_upwards [hEventually] with n hn
  have hn' : T ≤ ((n+1 : ℕ) : ℝ) := by push_cast; linarith only [hn]
  convert hB hT hr n hn' using 1
  push_cast
  ring

end NHBandPoisson
