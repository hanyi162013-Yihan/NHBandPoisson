module

public import NHBandPoisson.CrossoverBulkCompactLagReadout
public import NHBandPoisson.CrossoverBulkCompactTraceStencils
public import NHBandPoisson.CrossoverCompactStandardFilterCoordinates
public import NHBandPoisson.CrossoverCompactBridgeFrobeniusLagMean
public import NHBandPoisson.CrossoverBulkQuadraticTraceLimit
public import NHBandPoisson.CrossoverCenterAngularGaussianReference

/-! Fixed-lag covariance limits for the physical inverse-filtered
Hermitian logs on the compact spectral heat bridge. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Filter
open scoped Topology ENNReal Fin.CommRing Fin.IntCast Matrix.Norms.Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J[" l "]" => Fin (l+1)
local notation "G" => ComplexUnitary (Fin (k+1))
local notation "M" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ

def crossoverBulkAngularFilteredLog (q : ℝ) (ζ : G→M) (x : J[l]→G) : J[l]→M :=
  let a := ginibreAngularIncrementWeight q
  ginibreCyclicLinearFilterInverse (finRotate (l+1)).symm a (1-a) (l+1) (ζ ∘ x)

theorem isHermitian_crossoverBulkAngularFilteredLog (q : ℝ) (ζ : G→M)
    (hζ : ∀ u,(ζ u).IsHermitian) (x : J[l]→G) (i : J[l]) :
    (crossoverBulkAngularFilteredLog q ζ x i).IsHermitian := by
  change (crossoverBulkAngularFilteredLog q ζ x i)ᴴ=_
  simp only [crossoverBulkAngularFilteredLog,ginibreCyclicLinearFilterInverse,ginibreCyclicGeometricSum,
    Matrix.conjTranspose_smul,Matrix.conjTranspose_sum,Function.comp_apply,star_trivial,(hζ _).eq]

theorem measurable_crossoverBulkAngularFilteredLog (q : ℝ) (ζ : G→M) (hζ : Measurable ζ) :
    Measurable (crossoverBulkAngularFilteredLog (l:=l) q ζ) := by
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun u ↦ Measurable.of_eval fun v ↦ ?_
  unfold crossoverBulkAngularFilteredLog ginibreCyclicLinearFilterInverse ginibreCyclicGeometricSum
  simp only [Function.comp_apply,Matrix.smul_apply,Matrix.sum_apply]
  exact measurable_const.smul (Finset.measurable_sum _ fun j _ ↦ measurable_const.smul
    ((hζ.comp (measurable_pi_apply (((finRotate (l+1)).symm^[j]) i))).eval_matrix (i:=u) (j:=v)))

set_option maxHeartbeats 4200000 in
theorem crossoverBulkCompactTraceLag_angularFilteredLog_eq (q : ℝ) (hq : 0≤q) (hBulk : q<1)
    (ζ : G→M) (hζ : ∀ u,(ζ u).IsHermitian) (x : J[l]→G) {t : ℝ} (ht : 0<t) (d : J[l]) :
    let z := crossoverCompactStandardizedLog ζ t ∘ x
    let X (j : J[l]) := t*crossoverCompactFrobeniusLagSum j z
    crossoverBulkCompactTraceLag (crossoverBulkAngularFilteredLog q ζ x) d=
      ((2*(1-q)/3*crossoverBulkCompactLagReadout q d X:ℝ):ℂ) := by
  intro z X
  let a := ginibreAngularIncrementWeight q
  let b := 1-a
  let v := 2*(1-q)/3
  let Y := crossoverBulkAngularFilteredLog q ζ x
  let U := ginibreCyclicLinearFilterInverse (finRotate (l+1)).symm a b (l+1) z
  let Z := crossoverCompactCyclicFrobeniusFilter (crossoverScalarARWeight q (l+1)) z
  let α := Real.sqrt t*Real.sqrt v
  have hv : 0<v := by unfold v; linarith
  have hZ (i : J[l]) : Real.sqrt v • Z i=U i := by
    have h : Z i=(Real.sqrt v)⁻¹ • U i := crossoverCompactCyclicFrobeniusFilter_AR_eq q hq hBulk z i
    rw [h,smul_smul,mul_inv_cancel₀ (Real.sqrt_pos.mpr hv).ne',one_smul]
  have hY (i : J[l]) : Y i=α • crossoverCompactFrobeniusCoordinates (k+1) (Z i) := by
    have h : Y i=Real.sqrt t • crossoverCompactFrobeniusCoordinates (k+1) (U i) :=
      cyclicInverse_log_eq_crossoverCompactFrobeniusCoordinates (finRotate (l+1)).symm ht a b (l+1) ζ hζ x i
    rw [h,← hZ i,map_smul,smul_smul]
  have hα : α^2=t*v := by unfold α; rw [mul_pow,Real.sq_sqrt ht.le,Real.sq_sqrt hv.le]
  have hTrace (i j : J[l]) : (Y i*Y j).trace=((t*v*crossoverCompactFrobeniusDot (Z i) (Z j):ℝ):ℂ) := by
    rw [hY i,hY j,← Complex.coe_smul,← Complex.coe_smul,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.trace_smul,Matrix.trace_smul,trace_crossoverCompactFrobeniusCoordinates_mul]
    simp only [smul_eq_mul,← Complex.ofReal_mul,← mul_assoc,← pow_two,hα,crossoverCompactFrobeniusDot]
  change (∑ i,(Y i*Y (i+d)).trace)=((v*crossoverBulkCompactLagReadout q d X:ℝ):ℂ)
  simp only [hTrace,← Complex.ofReal_sum,← Finset.mul_sum]
  congr 1
  change t*v*crossoverCompactFrobeniusLagSum d Z=v*crossoverBulkCompactLagReadout q d X
  rw [show crossoverCompactFrobeniusLagSum d Z=_ from
    crossoverCompactFrobeniusLagSum_filter (crossoverScalarARWeight q (l+1)) d z]
  simp only [crossoverBulkCompactLagReadout,X,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

set_option maxHeartbeats 6800000 in
theorem exists_tendsto_integral_norm_crossoverBulkAngularHeatTraceLag_with_moments
    {δ q₀ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (h₀ : 0≤q₀) (h₀' : q₀≤1-δ)
    (q : ℕ→ℝ) (hq : Tendsto q atTop (𝓝 q₀))
    (hBulk : ∀ᶠ n in atTop,0≤q n ∧ q n≤1-δ)
    {r s T : ℝ} (hr : 0<r) (hs : 0<s) (hT : 0<T)
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop)
    (t : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T)) :
    ∃ (ε : ℝ) (ζ : G→M) (B : ℝ), 0<ε ∧ ε≤r ∧ Measurable ζ ∧ 0≤B ∧
      (∀ u,ζ u⁻¹= -ζ u) ∧ (∀ u,(ζ u).IsHermitian) ∧
      (∀ u,ginibreAngularStepEnergy u<ε → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ u,ε≤ginibreAngularStepEnergy u → ζ u=0) ∧ (∀ u,‖ζ u‖≤s) ∧
      (∀ p : ℕ,0<p → ∃ D>0,∀ v : ℝ,0<v → v≤1 →
        let η := (complexUnitaryHaar (Fin (k+1))).withDensity (ginibreSpectralHeatKernel (k+1) v)
        MemLp ζ (p:ℝ≥0∞) η ∧ eLpNorm ζ (p:ℝ≥0∞) η≤ENNReal.ofReal (D*Real.sqrt v)) ∧
      let ν n := ginibreSpectralHeatBridge (k+1) (t n) (l n)
      let Y (n : ℕ) (j : J[l n]) (x : J[l n]→G) :=
        crossoverBulkCompactTraceLag (crossoverBulkAngularFilteredLog (q n) ζ x) j
      (∀ᶠ n in atTop,∀ d,Integrable (Y n d) (ν n) ∧ (∫ x,‖Y n d x‖ ∂ν n)≤B) ∧
      ∀ d : ℤ,Tendsto (fun n ↦ ∫ x,‖Y n (Int.cast d) x-
        (((2*(1-q₀)/3)*(T*(k+1:ℝ)^2)*
          (crossoverScalarARParameter q₀^d.natAbs*crossoverScalarInfiniteVariance q₀):ℝ):ℂ)‖ ∂ν n)
        atTop (𝓝 0) := by
  obtain ⟨ε,ζ,B,hε,hεr,hζ,hB,hOdd,hHerm,hLog,hZero,hNorm,hLogMom,hMom,hLim⟩ :=
    exists_tendsto_integral_abs_crossoverCompactBridge_frobeniusLag (k+1) (by omega)
      hr hs hT l t ht ht₀ hTime hl
  let ν n := ginibreSpectralHeatBridge (k+1) (t n) (l n)
  let : ∀ n,IsProbabilityMeasure (ν n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge (k+1) (ht n) _
  let X (n : ℕ) (j : J[l n]) (x : J[l n]→G) :=
    t n*crossoverCompactFrobeniusLagSum j (crossoverCompactStandardizedLog ζ (t n) ∘ x)
  let Z (n : ℕ) (j : J[l n]) (x : J[l n]→G) := crossoverBulkCompactLagReadout (q n) j (fun i ↦ X n i x)
  let C := 2*(6/δ)^2*((1-(1-δ/4))⁻¹)^2*B
  have hC : 0≤C := by unfold C; positivity
  have hRead : ∀ᶠ n in atTop,∀ d,Integrable (Z n d) (ν n) ∧ (∫ x,‖Z n d x‖ ∂ν n)≤C :=
    eventually_integrable_crossoverBulkCompactLagReadout hδ hδ₁ q hBulk ν l X hB hMom
  let b (n : ℕ) : ℝ := 2*(1-q n)/3
  let b₀ : ℝ := 2*(1-q₀)/3
  have hb : Tendsto b atTop (𝓝 b₀) :=
    (((tendsto_const_nhds.sub hq).const_mul 2).div_const 3)
  have hPair : ∀ᶠ n in atTop,∀ d (x : J[l n]→G),
      crossoverBulkCompactTraceLag (crossoverBulkAngularFilteredLog (q n) ζ x) d=
        (b n:ℂ)*(Z n d x:ℂ) := by
    filter_upwards [hBulk] with n hn d x
    rw [← Complex.ofReal_mul]
    exact crossoverBulkCompactTraceLag_angularFilteredLog_eq (q n) hn.1 (by linarith [hn.2])
      ζ hHerm x (ht n) d
  refine ⟨ε,ζ,C,hε,hεr,hζ,hC,hOdd,hHerm,hLog,hZero,hNorm,hLogMom,?_⟩
  refine ⟨?_,?_⟩
  · filter_upwards [hRead,hBulk,hPair] with n hR hq' hp d
    have hInt : Integrable (fun x ↦ (Z n d x:ℂ)) (ν n) := Complex.ofRealCLM.integrable_comp (hR d).1
    simp_rw [hp]
    refine ⟨hInt.const_mul _,?_⟩
    simp only [norm_mul,Complex.norm_real,integral_const_mul]
    have hbn : ‖b n‖≤1 := by unfold b; rw [Real.norm_of_nonneg (by linarith [hq'.2])]; linarith [hq'.1]
    exact mul_le_of_le_one_left (integral_nonneg (fun _ ↦ norm_nonneg _)) hbn |>.trans (hR d).2
  · intro d
    let Z₀ := T*(k+1:ℝ)^2*(crossoverScalarARParameter q₀^d.natAbs*crossoverScalarInfiniteVariance q₀)
    have hLim' : Tendsto (fun n ↦ ∫ x,‖(Z n (Int.cast d) x:ℂ)-(Z₀:ℂ)‖ ∂ν n) atTop (𝓝 0) := by
      simpa only [Z,Z₀,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,Nat.cast_add,Nat.cast_one] using
        tendsto_integral_abs_crossoverBulkCompactLagReadout hδ hδ₁ h₀ h₀' q hq hBulk ν l hl X hB hMom hLim d
    have hI : ∀ᶠ n in atTop,Integrable (fun x ↦ (Z n (Int.cast d) x:ℂ)) (ν n) :=
      hRead.mono fun _ hn ↦ Complex.ofRealCLM.integrable_comp (hn _).1
    have h := tendsto_integral_norm_const_mul_sub_of_eventually_integrable ν
      (fun n x ↦ (Z n (Int.cast d) x:ℂ)) (fun n ↦ (b n:ℂ)) (Z₀:ℂ) (b₀:ℂ)
      hI (Complex.continuous_ofReal.continuousAt.tendsto.comp hb) hLim'
    refine h.congr' ?_
    filter_upwards [hPair] with n hn
    simp only [hn,← Complex.ofReal_mul,b₀,Z₀,mul_assoc]
    rfl

set_option maxHeartbeats 6800000 in
theorem exists_tendsto_integral_norm_crossoverBulkAngularHeatTraceLag
    {δ q₀ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (h₀ : 0≤q₀) (h₀' : q₀≤1-δ)
    (q : ℕ→ℝ) (hq : Tendsto q atTop (𝓝 q₀))
    (hBulk : ∀ᶠ n in atTop,0≤q n ∧ q n≤1-δ)
    {r s T : ℝ} (hr : 0<r) (hs : 0<s) (hT : 0<T)
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop)
    (t : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T)) :
    ∃ (ε : ℝ) (ζ : G→M) (B : ℝ), 0<ε ∧ ε≤r ∧ Measurable ζ ∧ 0≤B ∧
      (∀ u,ζ u⁻¹= -ζ u) ∧ (∀ u,(ζ u).IsHermitian) ∧
      (∀ u,ginibreAngularStepEnergy u<ε → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ u,ε≤ginibreAngularStepEnergy u → ζ u=0) ∧ (∀ u,‖ζ u‖≤s) ∧
      let ν n := ginibreSpectralHeatBridge (k+1) (t n) (l n)
      let Y (n : ℕ) (j : J[l n]) (x : J[l n]→G) :=
        crossoverBulkCompactTraceLag (crossoverBulkAngularFilteredLog (q n) ζ x) j
      (∀ᶠ n in atTop,∀ d,Integrable (Y n d) (ν n) ∧ (∫ x,‖Y n d x‖ ∂ν n)≤B) ∧
      ∀ d : ℤ,Tendsto (fun n ↦ ∫ x,‖Y n (Int.cast d) x-
        (((2*(1-q₀)/3)*(T*(k+1:ℝ)^2)*
          (crossoverScalarARParameter q₀^d.natAbs*crossoverScalarInfiniteVariance q₀):ℝ):ℂ)‖ ∂ν n)
        atTop (𝓝 0) := by
  obtain ⟨ε,ζ,B,hε,hεr,hζ,hB,hOdd,hHerm,hLog,hZero,hNorm,_,hLag⟩ :=
    exists_tendsto_integral_norm_crossoverBulkAngularHeatTraceLag_with_moments
      (k:=k) hδ hδ₁ h₀ h₀' q hq hBulk hr hs hT l hl t ht ht₀ hTime
  exact ⟨ε,ζ,B,hε,hεr,hζ,hB,hOdd,hHerm,hLog,hZero,hNorm,hLag⟩

end NHBandPoisson
