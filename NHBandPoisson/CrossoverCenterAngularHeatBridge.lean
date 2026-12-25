module

public import NHBandPoisson.CrossoverCenterAngularGaussianReference
public import NHBandPoisson.CrossoverCompactBridgeFrobeniusLagMean
public import NHBandPoisson.CrossoverCompactCriticalLagMean
public import NHBandPoisson.CrossoverCompactStandardFilterCoordinates

/-! The same angular trace-log jet converges in mean on the compact
spectral heat bridge, using the actual inverse-filtered matrix logs. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Filter
open scoped Topology ENNReal Kronecker Matrix.Norms.Operator Fin.IntCast Fin.NatCast Fin.CommRing

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "G" => ComplexUnitary (Fin k)
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "P" => Matrix (Fin k × Fin k) (Fin k × Fin k) ℂ

def crossoverCenterAngularHeatQuadratic (ζ : G → M) (x : J → G) : ℂ :=
  let a := ginibreAngularIncrementWeight 0
  let Y := ginibreCyclicLinearFilterInverse (finRotate (l+1)).symm a (1-a) (l+1) (ζ ∘ x)
  let K := ginibreFlatAugmentedSiteEdge (l+1) 0 ⊗ₖ (1:P)
  crossoverEdgeTraceLogCoefficient K
    (crossoverCenterAngularEdgePerturbation (fun i ↦ (-Complex.I) • Y i))
    (crossoverCenterAngularEdgePerturbation (fun i ↦ (-(1/2):ℂ) • Y i^2))

set_option maxHeartbeats 4100000 in
theorem crossoverCenterAngularHeatQuadratic_eq_lag
    (ζ : G → M) (hζ : ∀ u, (ζ u).IsHermitian) (x : J → G) {t : ℝ} (ht : 0<t) :
    let z := crossoverCompactStandardizedLog ζ t ∘ x
    let X (d : J) := t*crossoverCompactFrobeniusLagSum d z
    crossoverCenterAngularHeatQuadratic ζ x =
      ((k:ℂ)/3)*∑ d : J, crossoverCenterAngularTraceLogLag d *
        (crossoverCompactCriticalLagReadout d X:ℂ) := by
  intro z X
  let a := ginibreAngularIncrementWeight 0
  let b := 1-a
  let Y := ginibreCyclicLinearFilterInverse (finRotate (l+1)).symm a b (l+1) (ζ ∘ x)
  let U := ginibreCyclicLinearFilterInverse (finRotate (l+1)).symm a b (l+1) z
  let Z := crossoverCompactCyclicFrobeniusFilter (crossoverScalarARWeight 0 (l+1)) z
  let α := Real.sqrt t*Real.sqrt (2/3)
  have hZ (i : J) : Real.sqrt (2/3) • Z i = U i := by
    have h := crossoverCompactCyclicFrobeniusFilter_AR_eq 0 (by norm_num) (by norm_num) z i
    change Z i = _ at h
    rw [h]
    change Real.sqrt (2/3) • ((Real.sqrt (2*(1-(0:ℝ))/3))⁻¹ • U i) = U i
    simp only [sub_zero, mul_one]
    have hPos : 0 < Real.sqrt (2/3) := Real.sqrt_pos.mpr (by norm_num)
    rw [smul_smul, mul_inv_cancel₀ hPos.ne', one_smul]
  have hY (i : J) : Y i = α • crossoverCompactFrobeniusCoordinates k (Z i) := by
    have h := cyclicInverse_log_eq_crossoverCompactFrobeniusCoordinates
      (finRotate (l+1)).symm ht a b (l+1) ζ hζ x i
    change Y i = Real.sqrt t • crossoverCompactFrobeniusCoordinates k (U i) at h
    rw [h,← hZ i,map_smul,smul_smul]
  have hα : α^2=t*(2/3) := by rw [show α = Real.sqrt t*Real.sqrt (2/3) from rfl,
    mul_pow, Real.sq_sqrt ht.le, Real.sq_sqrt (by norm_num)]
  have hTrace (i j : J) : (Y i*Y j).trace = ((t*(2/3)*crossoverCompactFrobeniusDot (Z i) (Z j):ℝ):ℂ) := by
    rw [hY i,hY j,← Complex.coe_smul,← Complex.coe_smul,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.trace_smul,Matrix.trace_smul, trace_crossoverCompactFrobeniusCoordinates_mul]
    simp only [smul_eq_mul, ← Complex.ofReal_mul, ← mul_assoc, ← pow_two, hα, crossoverCompactFrobeniusDot]
  have hLag (d : J) : (∑ i, (Y i*Y (i+d)).trace) =
      (2/3:ℂ)*(crossoverCompactCriticalLagReadout d X:ℂ) := by
    simp only [hTrace, ← Complex.ofReal_sum, ← Finset.mul_sum, ← Complex.ofReal_div,
      ← Complex.ofReal_mul, ← Complex.ofReal_ofNat]
    congr 1
    have hC := crossoverCompactFrobeniusLagSum_filter (crossoverScalarARWeight 0 (l+1)) d z
    change (t*(2/3))*crossoverCompactFrobeniusLagSum d Z = (2/3)*crossoverCompactCriticalLagReadout d X
    rw [hC]
    simp only [crossoverCompactCriticalLagReadout, X, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  unfold crossoverCenterAngularHeatQuadratic
  change crossoverEdgeTraceLogCoefficient _ (crossoverCenterAngularEdgePerturbation (fun i ↦ (-Complex.I) • Y i))
    (crossoverCenterAngularEdgePerturbation (fun i ↦ (-(1/2):ℂ) • Y i^2)) = _
  rw [crossoverEdgeTraceLogCoefficient_center_angular_eq_lag]
  simp only [hLag]
  have hScale : (∑ d : J, crossoverCenterAngularTraceLogLag d *
      ((2/3:ℂ)*(crossoverCompactCriticalLagReadout d X:ℂ))) =
      (2/3:ℂ)*∑ d : J, crossoverCenterAngularTraceLogLag d *
        (crossoverCompactCriticalLagReadout d X:ℂ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    ring
  rw [hScale]
  ring

set_option maxHeartbeats 7500000 in
theorem exists_integrable_tendsto_integral_norm_crossoverCenterAngularHeatQuadratic
    (k : ℕ) (hk : 0<k) {δ s T : ℝ} (hδ : 0<δ) (hs : 0<s) (hT : 0<T)
    (l : ℕ → ℕ) (t : ℕ → ℝ) (ht : ∀ n, 0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T)) (hl : Tendsto l atTop atTop) :
    ∃ (ε : ℝ) (ζ : ComplexUnitary (Fin k)→Matrix (Fin k) (Fin k) ℂ),
      0<ε ∧ ε≤δ ∧ Measurable ζ ∧
      (∀ u, ζ u⁻¹= -ζ u) ∧ (∀ u, (ζ u).IsHermitian) ∧
      (∀ u, ginibreAngularStepEnergy u<ε → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ u, ε≤ginibreAngularStepEnergy u → ζ u=0) ∧ (∀ u, ‖ζ u‖≤s) ∧
      (∀ j : ℕ, 0<j → ∃ C>0, ∀ t : ℝ, 0<t → t≤1 →
        let η := (complexUnitaryHaar (Fin k)).withDensity (ginibreSpectralHeatKernel k t)
        MemLp ζ (j:ℝ≥0∞) η ∧ eLpNorm ζ (j:ℝ≥0∞) η≤ENNReal.ofReal (C*Real.sqrt t)) ∧
      (∀ᶠ n in atTop, Integrable (crossoverCenterAngularHeatQuadratic (l:=l n) ζ)
        (ginibreSpectralHeatBridge k (t n) (l n))) ∧
      Tendsto (fun n ↦ ∫ x, ‖crossoverCenterAngularHeatQuadratic ζ x-
        ((-5*T*(k:ℝ)^3/24:ℝ):ℂ)‖ ∂ginibreSpectralHeatBridge k (t n) (l n)) atTop (𝓝 0) := by
  obtain ⟨ε,ζ,B,hε,hεδ,hζ,hB,hOdd,hHerm,hLog,hZero,hNorm,hMom,hRaw⟩ :=
    exists_tendsto_integral_abs_crossoverCompactBridge_frobeniusLag k hk hδ hs hT l t ht ht₀ hTime hl
  refine ⟨ε,ζ,hε,hεδ,hζ,hOdd,hHerm,hLog,hZero,hNorm,hMom,?_⟩
  let ν n := ginibreSpectralHeatBridge k (t n) (l n)
  let : ∀ n, IsProbabilityMeasure (ν n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge k (ht n) _
  let X (n : ℕ) (d : Fin (l n+1)) (x : Fin (l n+1)→ComplexUnitary (Fin k)) :=
    t n*crossoverCompactFrobeniusLagSum d (crossoverCompactStandardizedLog ζ (t n) ∘ x)
  let Y (n : ℕ) (d : Fin (l n+1)) (x : Fin (l n+1)→ComplexUnitary (Fin k)) : ℂ :=
    crossoverCompactCriticalLagReadout d (fun j ↦ X n j x)
  let m (j : ℤ) : ℂ := (((k:ℝ)^2 * crossoverScalarPairLagAverageLimit 0 T j true true:ℝ):ℂ)
  let B₁ := 1800*B+T*(k:ℝ)^2*(3*Real.sqrt 3/2)
  have hB₁ : 0≤B₁ := by unfold B₁; positivity
  have hY (j : ℤ) : Tendsto (fun n ↦ ∫ x, ‖Y n (Int.cast j) x-m j‖ ∂ν n) atTop (𝓝 0) := by
    have h := tendsto_integral_abs_crossoverCompactCriticalLagReadout ν l hl X hB hRaw.1 hRaw.2 j
    have he : ((T*(k:ℝ)^2)*((Real.sqrt 3-2)^j.natAbs*(3*Real.sqrt 3/2)):ℝ) =
        (k:ℝ)^2*crossoverScalarPairLagAverageLimit 0 T j true true := by
      simp only [crossoverScalarPairLagAverageLimit, ite_true, crossoverScalarARParameter_critical,
        crossoverScalarInfiniteVariance_critical]
      ring
    rw [he] at h
    simpa only [Y,m,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using h
  have hB₀ (j : ℤ) : ‖m j‖≤B₁ := by
    have hr : |Real.sqrt 3-2|≤1 := by
      have hh : (Real.sqrt 3)^2=3 := Real.sq_sqrt (by norm_num)
      rw [abs_le]
      constructor <;> nlinarith only [hh, Real.sqrt_nonneg 3]
    simp only [m, Complex.norm_real, Real.norm_eq_abs, crossoverScalarPairLagAverageLimit,
      ite_true,crossoverScalarARParameter_critical,crossoverScalarInfiniteVariance_critical,
      abs_mul,abs_pow,abs_of_nonneg (sq_nonneg (k:ℝ)),abs_of_pos hT,
      abs_of_nonneg (by positivity : (0:ℝ)≤3*Real.sqrt 3/2)]
    unfold B₁
    calc
      _ ≤ (k:ℝ)^2 * (T * (1*(3*Real.sqrt 3/2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg _) hr) (by positivity)) hT.le) (sq_nonneg _)
      _ = T*(k:ℝ)^2*(3*Real.sqrt 3/2) := by ring
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  have hYM := eventually_integrable_crossoverCompactCriticalLagReadout ν l X hB hRaw.1
  have hI : ∀ᶠ n in atTop, ∀ d, Integrable (Y n d) (ν n) := by
    filter_upwards [hYM] with n hn d
    exact Complex.ofRealCLM.integrable_comp (hn d).1
  have hYM' : ∀ᶠ n in atTop, ∀ d, (∫ x, ‖Y n d x‖ ∂ν n)≤B₁ := by
    filter_upwards [hYM] with n hn d
    simpa only [Y,Complex.norm_real] using
      (hn d).2.trans (le_add_of_nonneg_right (by positivity : 0≤T*(k:ℝ)^2*(3*Real.sqrt 3/2)))
  obtain ⟨C,r,hC,hr,hr₁,H⟩ := exists_crossoverCenterAngularTraceLogLag_geometric
  have hBound : ∀ᶠ n in atTop, ∀ j : Fin (l n+1),
      ‖crossoverCenterAngularTraceLogLag j‖≤C*r^(cyclicBlockDistance j 0) := by
    filter_upwards [hl.eventually_ge_atTop 2] with n hn
    exact H (l n) (by omega)
  have h := tendsto_integral_norm_crossoverCyclicLagSum_sub ν l hl (fun _ ↦ crossoverCenterAngularTraceLogLag)
    crossoverCenterAngularInfiniteTraceLogLag Y m hI hC.le hr.le hr₁ hB₁ hBound hYM' hB₀
    (tendsto_crossoverCenterAngularTraceLogLag l hl) hY
  have hMean :
      (∑' j : ℤ, crossoverCenterAngularInfiniteTraceLogLag j*m j)=
        ((k:ℝ)^2*(-5*T/8):ℝ) := by
    have hEq (j : ℤ) : crossoverCenterAngularInfiniteTraceLogLag j*m j =
        (k:ℂ)^2*(crossoverCenterAngularInfiniteTraceLogLag j*
          (crossoverScalarPairLagAverageLimit 0 T j true true:ℂ)) := by
      unfold m
      push_cast
      ring
    simp only [hEq,tsum_mul_left,tsum_crossoverCenterAngularInfiniteTraceLogLag]
    push_cast
    ring
  refine ⟨?_,?_⟩
  · filter_upwards [hI] with n hn
    have hInt : Integrable (fun x ↦ ((k:ℂ)/3)*∑ d : Fin (l n+1),
        crossoverCenterAngularTraceLogLag d*Y n d x) (ν n) :=
      (integrable_finsetSum _ fun d _ ↦ (hn d).const_mul _).const_mul _
    exact hInt.congr (ae_of_all _ fun x ↦
      (crossoverCenterAngularHeatQuadratic_eq_lag ζ hHerm x (ht n)).symm)
  have hScaled := h.const_mul ‖(k:ℂ)/3‖
  rw [mul_zero] at hScaled
  refine hScaled.congr ?_
  intro n
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  change ‖(k:ℂ)/3‖ * ‖(∑ i, crossoverCenterAngularTraceLogLag i*Y n i x) -
    (∑' h : ℤ, crossoverCenterAngularInfiniteTraceLogLag h*m h)‖ =
      ‖crossoverCenterAngularHeatQuadratic ζ x-((-5*T*(k:ℝ)^3/24:ℝ):ℂ)‖
  rw [crossoverCenterAngularHeatQuadratic_eq_lag ζ hHerm x (ht n), hMean]
  have hTarget : ((-5*T*(k:ℝ)^3/24:ℝ):ℂ)=((k:ℂ)/3)*(((k:ℝ)^2*(-5*T/8):ℝ):ℂ) := by
    push_cast
    ring
  rw [hTarget, ← mul_sub, norm_mul]

set_option maxHeartbeats 7500000 in
theorem exists_tendsto_integral_norm_crossoverCenterAngularHeatQuadratic
    (k : ℕ) (hk : 0<k) {δ s T : ℝ} (hδ : 0<δ) (hs : 0<s) (hT : 0<T)
    (l : ℕ → ℕ) (t : ℕ → ℝ) (ht : ∀ n, 0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T)) (hl : Tendsto l atTop atTop) :
    ∃ (ε : ℝ) (ζ : ComplexUnitary (Fin k)→Matrix (Fin k) (Fin k) ℂ),
      0<ε ∧ ε≤δ ∧ Measurable ζ ∧
      (∀ u, ζ u⁻¹= -ζ u) ∧ (∀ u, (ζ u).IsHermitian) ∧
      (∀ u, ginibreAngularStepEnergy u<ε → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ u, ε≤ginibreAngularStepEnergy u → ζ u=0) ∧ (∀ u, ‖ζ u‖≤s) ∧
      (∀ j : ℕ, 0<j → ∃ C>0, ∀ t : ℝ, 0<t → t≤1 →
        let η := (complexUnitaryHaar (Fin k)).withDensity (ginibreSpectralHeatKernel k t)
        MemLp ζ (j:ℝ≥0∞) η ∧ eLpNorm ζ (j:ℝ≥0∞) η≤ENNReal.ofReal (C*Real.sqrt t)) ∧
      Tendsto (fun n ↦ ∫ x, ‖crossoverCenterAngularHeatQuadratic ζ x-
        ((-5*T*(k:ℝ)^3/24:ℝ):ℂ)‖ ∂ginibreSpectralHeatBridge k (t n) (l n)) atTop (𝓝 0) := by
  obtain ⟨ε,ζ,hε,hεδ,hζ,hOdd,hHerm,hLog,hZero,hNorm,hMom,_,hMean⟩ :=
    exists_integrable_tendsto_integral_norm_crossoverCenterAngularHeatQuadratic
      k hk hδ hs hT l t ht ht₀ hTime hl
  exact ⟨ε,ζ,hε,hεδ,hζ,hOdd,hHerm,hLog,hZero,hNorm,hMom,hMean⟩

end NHBandPoisson
