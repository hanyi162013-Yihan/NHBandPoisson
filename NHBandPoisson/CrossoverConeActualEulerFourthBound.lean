module

public import NHBandPoisson.CrossoverConeActualEulerConditionalFourth
public import NHBandPoisson.CrossoverConeActualEulerMomentEnvelope
public import NHBandPoisson.CrossoverConeActualEulerGenerator
public import NHBandPoisson.CrossoverFreeCholeskyRebaseLaw

/-! The conditional shear estimate and the diagonal exponential
estimate close the actual transition's fourth-moment induction. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal Topology Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "E[" k "]" => EuclideanSpace ℝ (GinibreHermitianComponent k)
local notation "V[" k "]" => C(unitInterval,EuclideanSpace ℝ (Fin k × Fin 2))
local notation "X[" k "]" => C(unitInterval,Fin k → ℝ) × C(unitInterval,Fin k → Fin k → ℂ)
local notation "Z[" k "]" => X[k+1] × crossoverCholeskyEndpointSpace k
local notation "I[" k "]" => ℝ × (Z[k] × P)

private theorem add_pow_four_le (a b : ℝ) :
    (a+b)^4 ≤ 8*(a^4+b^4) := by
  have h : (a+b)^2 ≤ 2*(a^2+b^2) := by nlinarith only [sq_nonneg (a-b)]
  have h₂ := pow_le_pow_left₀ (sq_nonneg (a+b)) h 2
  nlinarith only [h₂,sq_nonneg (a^2-b^2)]

set_option maxHeartbeats 3000000 in
private theorem exists_crossoverCholeskyMomentEnvelope_fiber_bound (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : Z[k]) (b : P) {s : ℝ}, 0 ≤ s → s ≤ 1 →
      (∀ t,crossoverPositiveShearPathWeight (k+1) (p.1,t) = p.1.2 t) →
      (∫⁻ z : V[k+1], ENNReal.ofReal (crossoverCholeskyMomentEnvelope (k+1)
        (crossoverQuadraticStateExtend (k+1) ((p.1,s • b),s • z),(p.2,(b 1,z 1))) ^ 4)
        ∂(crossoverFreeCholeskyShearFiber (k+1) zero_lt_one (p.1,s • b) : Measure V[k+1])) ≤
        ENNReal.ofReal C * ENNReal.ofReal (crossoverCholeskyMomentEnvelope k p ^ 4) *
          ENNReal.ofReal (Real.exp (8 * ‖b‖)) := by
  obtain ⟨C,hC,hMesh⟩ := exists_lintegral_norm_fourth_crossoverFreeCholeskyShearFiber_unit_le (k+1)
  refine ⟨8*4^4*(1+2*C),by positivity,?_⟩
  intro p b s hs h₁ hp
  let Q := Real.exp ‖b‖
  let A := crossoverCholeskyMomentEnvelope k p
  let μ := (crossoverFreeCholeskyShearFiber (k+1) zero_lt_one (p.1,s • b) : Measure V[k+1])
  have hA : 1 ≤ A := one_le_crossoverCholeskyMomentEnvelope k p
  have hQ : 1 ≤ Q := Real.one_le_exp (norm_nonneg b)
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hQ₀ : 0 ≤ Q := zero_le_one.trans hQ
  have hQA : 1 ≤ Q^4 * A^4 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hQ) (one_le_pow₀ hA)
  have hQpow : Q^4 ≤ Q^8 := by
    rw [show (8:ℕ) = 4+4 by decide,pow_add]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hQ)
  have hZ : (∫⁻ z : V[k+1], ENNReal.ofReal (‖z‖ ^ 4) ∂μ) ≤ ENNReal.ofReal (2*C*Q^4*A^4) := by
    apply (hMesh p.1 (s • b)).trans
    apply ENNReal.ofReal_le_ofReal
    have hS : ‖s • b‖ ≤ ‖b‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs]
      exact mul_le_of_le_one_left (norm_nonneg _) h₁
    have hI : ‖crossoverCholeskyInverseWeightPath (k+1) p.1‖ ≤ A := by
      unfold A crossoverCholeskyMomentEnvelope
      linarith only [norm_nonneg (crossoverCholeskyEulerCoordinates k p.2)]
    have hM : (Real.exp ‖s • b‖ * ‖crossoverCholeskyInverseWeightPath (k+1) p.1‖)^4 ≤ Q^4*A^4 := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      exact mul_le_mul (Real.exp_le_exp.mpr hS) hI (norm_nonneg _) hQ₀
    have hSum : 1 + (Real.exp ‖s • b‖ * ‖crossoverCholeskyInverseWeightPath (k+1) p.1‖)^4 ≤
        2*(Q^4*A^4) := by linarith only [hM,hQA]
    convert mul_le_mul_of_nonneg_left hSum hC.le using 1
    ring
  let B := 8*4^4*Q^4
  have hB : 0 ≤ B := by unfold B; positivity
  let g (z : V[k+1]) := ENNReal.ofReal (‖z‖ ^ 4)
  have hg : Measurable g := (continuous_norm.pow 4).measurable.ennreal_ofReal
  have hg' : Measurable (fun z ↦ ENNReal.ofReal (A^4) + g z) := measurable_const.add hg
  calc
    _ ≤ ∫⁻ z : V[k+1], ENNReal.ofReal B * (ENNReal.ofReal (A^4) + g z) ∂μ := by
      apply lintegral_mono
      intro z
      change _ ≤ ENNReal.ofReal B * (ENNReal.ofReal (A^4) + ENNReal.ofReal (‖z‖^4))
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_mul hB]
      apply ENNReal.ofReal_le_ofReal
      have hL := crossoverCholeskyMomentEnvelope_succ_le k p b z hs h₁ hp
      have hL' := pow_le_pow_left₀
        (zero_le_one.trans (one_le_crossoverCholeskyMomentEnvelope (k+1) _)) hL 4
      apply hL'.trans
      unfold B
      convert mul_le_mul_of_nonneg_left (add_pow_four_le A ‖z‖) (by positivity : 0 ≤ 4^4*Q^4) using 1 <;> ring
    _ = ENNReal.ofReal B * (ENNReal.ofReal (A^4) + ∫⁻ z, g z ∂μ) := by
      rw [lintegral_const_mul _ hg']
      change _ * (∫⁻ z, (fun _ : V[k+1] ↦ ENNReal.ofReal (A^4)) z + g z ∂μ) = _
      rw [lintegral_add_left measurable_const,lintegral_const]
      simp only [measure_univ,mul_one]
    _ ≤ ENNReal.ofReal B * (ENNReal.ofReal (A^4) + ENNReal.ofReal (2*C*Q^4*A^4)) := by
      exact mul_le_mul' le_rfl (add_le_add_right hZ _)
    _ ≤ _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_mul hB,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 8*4^4*(1+2*C)),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 8*4^4*(1+2*C)*A^4)]
      apply ENNReal.ofReal_le_ofReal
      have hExp : Q^8 = Real.exp (8*‖b‖) := by unfold Q; rw [← Real.exp_nat_mul]; norm_num
      rw [← hExp]
      have hP := mul_le_mul_of_nonneg_left hQpow (by positivity : 0 ≤ 8*4^4*A^4)
      unfold B
      nlinarith only [hP]

set_option maxHeartbeats 5000000 in
theorem exists_lintegral_crossoverCholeskyMomentEnvelope_fourth_le (v : ℕ → ℝ) (k : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {T : ℝ}, 0 < T → T ≤ 1 →
      (∫⁻ p : Z[k], ENNReal.ofReal (crossoverCholeskyMomentEnvelope k p ^ 4)
        ∂(crossoverFreeCholeskyTangentCoordinates v k T : Measure Z[k])) ≤ C := by
  let F (j : ℕ) (p : Z[j]) := ENNReal.ofReal (crossoverCholeskyMomentEnvelope j p ^ 4)
  let G (b : P) := ENNReal.ofReal (Real.exp (8*‖b‖))
  have hF (j : ℕ) : Measurable (F j) := ((continuous_crossoverCholeskyMomentEnvelope j).pow 4).measurable.ennreal_ofReal
  have hG : Measurable G := by unfold G; fun_prop
  induction k with
  | zero =>
    obtain ⟨D,hD,hDbd⟩ := exists_lintegral_exp_norm_crossoverCholeskyNormalizedDiagonalFamily_le
      (v 0) (a := 8) (by norm_num)
    refine ⟨ENNReal.ofReal (4^4)*D,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD,?_⟩
    intro T hT h₁
    let s := Real.sqrt T
    let H (b : P) := ((crossoverRankOneLogVector (s • b),crossoverRankOnePositivePath (s • b)),b 1)
    let μ := (crossoverCholeskyNormalizedDiagonalFamily (v 0) T : Measure P)
    have hH : Measurable H := (((continuous_crossoverRankOneLogVector.prodMk
      continuous_crossoverRankOnePositivePath).comp (continuous_id.const_smul s)).prodMk (continuous_eval_const 1)).measurable
    change (∫⁻ p, F 0 p ∂μ.map H) ≤ _
    rw [lintegral_map (hF 0) hH]
    apply le_trans _ (mul_le_mul' le_rfl (hDbd hT.le h₁))
    change _ ≤ ENNReal.ofReal (4^4) * ∫⁻ b, G b ∂μ
    rw [← lintegral_const_mul _ hG]
    apply lintegral_mono
    intro b
    change F 0 (H b) ≤ ENNReal.ofReal (4^4) * ENNReal.ofReal (Real.exp (8*‖b‖))
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hs : s ≤ 1 := by simpa [s] using Real.sqrt_le_sqrt h₁
    have hE := crossoverCholeskyMomentEnvelope_rank_one_le (Real.sqrt_nonneg T) hs b
    apply (pow_le_pow_left₀ (zero_le_one.trans (one_le_crossoverCholeskyMomentEnvelope 0 _)) hE 4).trans
    rw [mul_pow,← Real.exp_nat_mul]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by norm_num; linarith [norm_nonneg b])) (by positivity)
  | succ k ih =>
    obtain ⟨C,hC,hCbd⟩ := ih
    obtain ⟨D,hD,hDbd⟩ := exists_lintegral_exp_norm_crossoverCholeskyNormalizedDiagonalFamily_le
      (v (k+1)) (a := 8) (by norm_num)
    obtain ⟨B,hB,hFiber⟩ := exists_crossoverCholeskyMomentEnvelope_fiber_bound k
    refine ⟨ENNReal.ofReal B*(C*D),ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hC hD),?_⟩
    intro T hT h₁
    let K := probabilityMeasureKernelOfContinuous _ (continuous_crossoverFreeCholeskyTangentCoordinateStep k)
    let Q := crossoverFreeCholeskyTangentCoordinates v k T
    let L := crossoverCholeskyNormalizedDiagonalFamily (v (k+1)) T
    let μ := ((diracProba T).prod (Q.prod L) : Measure I[k])
    let ν := (Q : Measure Z[k]).prod (L : Measure P)
    let e (p : Z[k] × P) : I[k] := (T,p)
    have he : Measurable e := measurable_const.prodMk measurable_id
    let ψ (p : Z[k] × P) := ∫⁻ y, F (k+1) y ∂K (e p)
    have hψ : Measurable (fun p : I[k] ↦ ∫⁻ y, F (k+1) y ∂K p) :=
      (Measure.measurable_lintegral (hF (k+1))).comp K.measurable
    have hμ : μ = ν.map e := by
      unfold μ ν
      rw [ProbabilityMeasure.toMeasure_prod,ProbabilityMeasure.toMeasure_prod]
      exact Measure.dirac_prod T
    have hProd : Measurable (fun p : Z[k] × P ↦ F k p.1 * G p.2) :=
      ((hF k).comp measurable_fst).mul (hG.comp measurable_snd)
    have hFixed : ∀ᵐ p ∂(Q : Measure Z[k]),∀ t,crossoverPositiveShearPathWeight (k+1) (p.1,t) = p.1.2 t := by
      have hQ := crossoverFreeCholeskyTangentCoordinates_map_state hT v k
      have hQ' : (Q : Measure Z[k]).map Prod.fst = (crossoverFreeCholeskyState hT v k : Measure X[k+1]) := by
        rw [← ProbabilityMeasure.toMeasure_map]
        exact congrArg (fun q : ProbabilityMeasure X[k+1] ↦ (q : Measure X[k+1])) hQ
      apply (ae_map_iff measurable_fst.aemeasurable (measurableSet_crossoverCholeskyState_fixed (k+1))).mp
      rw [hQ']
      exact ae_crossoverFreeCholeskyState_fixed hT v k
    have hFixed' : ∀ᵐ p ∂ν,∀ t,crossoverPositiveShearPathWeight (k+1) (p.1.1,t) = p.1.1.2 t :=
      (Measure.ae_prod_iff_ae_ae (measurable_fst.comp measurable_fst
        (measurableSet_crossoverCholeskyState_fixed (k+1)))).mpr
        (hFixed.mono fun _ hp ↦ ae_of_all _ fun _ ↦ hp)
    change (∫⁻ p, F (k+1) p ∂μ.bind K) ≤ _
    rw [Measure.lintegral_bind K.measurable.aemeasurable (hF (k+1)).aemeasurable,hμ,lintegral_map hψ he]
    change (∫⁻ p, ψ p ∂ν) ≤ _
    calc
      _ ≤ ∫⁻ p : Z[k] × P, ENNReal.ofReal B * (F k p.1 * G p.2) ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [hFixed'] with ⟨p,b⟩ hp
        let s := Real.sqrt T
        let H (z : V[k+1]) :=
          (crossoverQuadraticStateExtend (k+1) ((p.1,s • b),s • z),(p.2,(b 1,z 1)))
        have hH : Measurable H :=
          (((continuous_crossoverQuadraticStateExtend (k+1)).comp
            (continuous_const.prodMk (continuous_id.const_smul s))).prodMk
            (continuous_const.prodMk (continuous_const.prodMk (continuous_eval_const 1)))).measurable
        change (∫⁻ y, F (k+1) y ∂((crossoverFreeCholeskyShearFiber (k+1) zero_lt_one (p.1,s • b)).map H :
          Measure Z[k+1])) ≤ _
        rw [ProbabilityMeasure.toMeasure_map,lintegral_map (hF (k+1)) hH,← mul_assoc]
        have hs : s ≤ 1 := by simpa [s] using Real.sqrt_le_sqrt h₁
        exact hFiber p b (Real.sqrt_nonneg T) hs hp
      _ = ENNReal.ofReal B * ((∫⁻ p, F k p ∂(Q : Measure Z[k])) * (∫⁻ b, G b ∂(L : Measure P))) := by
        rw [lintegral_const_mul _ hProd,lintegral_prod_mul (hF k).aemeasurable hG.aemeasurable]
      _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' (hCbd hT h₁) (hDbd hT.le h₁))

theorem exists_crossoverFreeWeylNormalizedEulerCoordinateLaw_fourth_le (k : ℕ) :
    ∃ B : ℝ, ∀ {T : ℝ}, 0 < T → T ≤ 1 →
      MemLp (id : E[k+1] → E[k+1]) 4 (crossoverFreeWeylNormalizedEulerCoordinateLaw T k) ∧
      (∫ u : E[k+1], ‖u‖ ^ 4 ∂(crossoverFreeWeylNormalizedEulerCoordinateLaw T k : Measure E[k+1])) ≤ B := by
  let v (i : ℕ) := ((k : ℝ) - 2*i)/4
  obtain ⟨C,hC,hBound⟩ := exists_lintegral_crossoverCholeskyMomentEnvelope_fourth_le v k
  refine ⟨C.toReal,?_⟩
  intro T hT h₁
  let μ := (crossoverFreeWeylNormalizedEulerCoordinateLaw T k : Measure E[k+1])
  let f (u : E[k+1]) := ‖u‖^4
  have hf : Continuous f := continuous_norm.pow 4
  have hf₀ (u : E[k+1]) : 0 ≤ f u := by unfold f; positivity
  have hCap : (∫⁻ u, ENNReal.ofReal (f u) ∂μ) ≤ C := by
    have hRead : Measurable (fun y ↦ ENNReal.ofReal (f (crossoverCholeskyEulerCoordinates k y))) :=
      hf.measurable.ennreal_ofReal.comp (continuous_crossoverCholeskyEulerCoordinates k).measurable
    unfold μ crossoverFreeWeylNormalizedEulerCoordinateLaw
    rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
      lintegral_map hf.measurable.ennreal_ofReal (continuous_crossoverCholeskyEulerCoordinates k).measurable,
      lintegral_map hRead measurable_snd]
    apply le_trans _ (hBound hT h₁)
    apply lintegral_mono
    intro p
    apply ENNReal.ofReal_le_ofReal
    apply pow_le_pow_left₀ (norm_nonneg _)
    unfold crossoverCholeskyMomentEnvelope
    linarith [norm_nonneg (crossoverCholeskyInverseWeightPath (k+1) p.1)]
  have hFinite : (∫⁻ u, ENNReal.ofReal (f u) ∂μ) < ∞ := hCap.trans_lt hC.lt_top
  have hI : Integrable f μ := by
    refine ⟨hf.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp_rw [Real.norm_of_nonneg (hf₀ _)]
    exact hFinite
  have hL : MemLp (id : E[k+1] → E[k+1]) 4 μ := by
    have hId : AEStronglyMeasurable (id : E[k+1] → E[k+1]) μ := continuous_id.aestronglyMeasurable
    rw [memLp_iff,eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num) hId]
    have hPow (u : E[k+1]) : ‖id u‖ₑ ^ (4 : ℝ≥0∞).toReal = ENNReal.ofReal (f u) := by
      rw [id_eq,ENNReal.toReal_ofNat,← ofReal_norm]
      change ENNReal.ofReal ‖u‖ ^ ((4:ℕ):ℝ) = ENNReal.ofReal (‖u‖ ^ 4)
      rw [ENNReal.rpow_natCast,ENNReal.ofReal_pow (norm_nonneg u)]
    simp only [hPow]
    exact hFinite
  refine ⟨hL,?_⟩
  change (∫ u, f u ∂μ) ≤ C.toReal
  rw [← ENNReal.toReal_ofReal (integral_nonneg hf₀),ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hf₀)]
  exact ENNReal.toReal_mono hC hCap

theorem exists_crossoverConeActualStep_radial_generator
    (k : ℕ) (f : (Fin (k+1) → ℝ) → ℝ) {x : Fin (k+1) → ℝ} (hx : StrictMono x)
    (hf : ContDiffAt ℝ 3 f x) :
    ∃ G : E[k+1] → ℝ, ContDiff ℝ 3 G ∧ HasCompactSupport G ∧
      G =ᶠ[𝓝 0] crossoverConeSpectralEulerTest f x ∧
      Tendsto (fun T ↦ ((∫ u, G u ∂(crossoverFreeWeylEulerCoordinateLaw T k : Measure E[k+1])) - G 0) / T)
        (𝓝[>] (0 : ℝ)) (𝓝 ((1 / 2 : ℝ) * crossoverConeRadialLaplacian f x)) := by
  obtain ⟨B,hB⟩ := exists_crossoverFreeWeylNormalizedEulerCoordinateLaw_fourth_le k
  apply exists_crossoverConeActualStep_radial_generator_of_normalized_fourth k f hx hf (B := B)
  have hUpper : ∀ᶠ T : ℝ in 𝓝[>] (0:ℝ), T < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0:ℝ) < 1))
  filter_upwards [self_mem_nhdsWithin, hUpper] with T hT h₁
  exact hB (show 0 < T from hT) h₁.le

end NHBandPoisson
