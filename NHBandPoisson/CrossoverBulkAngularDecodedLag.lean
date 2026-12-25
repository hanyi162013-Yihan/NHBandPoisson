module

public import NHBandPoisson.CrossoverBulkAngularHeatLag
public import NHBandPoisson.CrossoverCompactInverseQuadratic
public import NHBandPoisson.CrossoverCompactBridgeLogEnergy
public import NHBandPoisson.GinibreCyclicChartInverseMap
public import NHBandPoisson.GinibreMatrixNormComparison

/-! On the moving heat chart, all circular lags of the decoded
logarithms agree with the inverse-filtered lags up to a vanishing error. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped BigOperators Topology ENNReal Matrix.Norms.Operator Fin.CommRing

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J[" l "]" => Fin (l+1)
local notation "G" => ComplexUnitary (Fin (k+1))
local notation "M" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ

theorem norm_sub_crossoverBulkCompactTraceLag_le_of_bounds
    (X Y : J[l]→M) {r s e : ℝ} (hs : 0≤s) (he : 0≤e)
    (hX : ∀ i,‖X i‖≤r) (hY : ∀ i,‖Y i‖≤s) (hD : ∀ i,‖X i-Y i‖≤e) (d : J[l]) :
    ‖crossoverBulkCompactTraceLag X d-crossoverBulkCompactTraceLag Y d‖≤
      (l+1:ℝ)*((k+1:ℝ)*((r+s)*e)) := by
  have h (i : J[l]) : ‖(X i*X (i+d)).trace-(Y i*Y (i+d)).trace‖≤
      (k+1:ℝ)*((r+s)*e) := by
    rw [← Matrix.trace_sub]
    refine (norm_trace_le_card_mul_ginibreMatrixOperatorNorm _).trans ?_
    simp only [ginibreMatrixOperatorNorm,Nat.cast_add,Nat.cast_one]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [show X i*X (i+d)-Y i*Y (i+d)=
      (X i-Y i)*X (i+d)+Y i*(X (i+d)-Y (i+d)) by noncomm_ring]
    refine (norm_add_le _ _).trans ((add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul (hD i) (hX _) (norm_nonneg _) he))
      ((norm_mul_le _ _).trans (mul_le_mul (hY i) (hD _) (norm_nonneg _) hs))).trans_eq ?_)
    ring
  unfold crossoverBulkCompactTraceLag
  rw [← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ h i).trans_eq
    (by simp [nsmul_eq_mul]))

set_option maxHeartbeats 5500000 in
theorem tendsto_measureReal_crossoverBulkCompactTraceLag_decoded_sub
    {T qMax b C : ℝ} (hT : 0<T) (hqMax₀ : 0≤qMax) (hqMax : qMax<1)
    (hb : 0≤b) (hb' : b<1) (hC : 0≤C)
    (q : ℕ→ℝ) (hq : ∀ᶠ n in atTop,q n∈Icc (0:ℝ) qMax)
    (l : ℕ→ℕ) (t : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T)) (hl : Tendsto l atTop atTop)
    (ζ : G→M) {D : ℝ} (hD : 0≤D)
    (hMom : ∀ u : ℝ, 0<u → u≤1 →
      let η := (complexUnitaryHaar (Fin (k+1))).withDensity (ginibreSpectralHeatKernel (k+1) u)
      MemLp ζ 40 η ∧ eLpNorm ζ 40 η≤ENNReal.ofReal (D*Real.sqrt u))
    (X : ∀ n,(J[l n]→G)→J[l n]→M)
    (hTr : ∀ᶠ n in atTop,∀ x,
      let a := ginibreAngularIncrementWeight (q n)
      ginibreCyclicIncrementTransfer (finRotate (l n+1)).symm a (1-a) (X n x)=ζ ∘ x)
    (hMem : ∀ᶠ n in atTop,∀ x i,
      ‖X n x i‖≤C*ginibreGeometricMemory (finRotate (l n+1)).symm b (fun j ↦ ‖ζ (x j)‖) i) :
    let ν n := ginibreSpectralHeatBridge (k+1) (t n) (l n)
    let Y n (x : J[l n]→G) := crossoverBulkAngularFilteredLog (q n) ζ x
    ∀ ε>0,Tendsto (fun n ↦ (ν n).real
      {x | ∃ d,ε<‖crossoverBulkCompactTraceLag (X n x) d-crossoverBulkCompactTraceLag (Y n x) d‖})
      atTop (𝓝 0) := by
  intro ν Y ε hε
  obtain ⟨A,δ,hA,hδ,hInv⟩ := exists_norm_crossoverCompactInverse_sub_quadratic_le
    (k:=k+1) (Nat.succ_pos _) hqMax₀ hqMax
  let C₀ := C/(1-b)
  have hC₀ : 0≤C₀ := div_nonneg hC (by linarith)
  let ρ n := crossoverCompactMovingLogRadius (t n)
  let r n := C₀*ρ n
  have hr₀ (n : ℕ) : 0≤r n := mul_nonneg hC₀ (crossoverCompactMovingLogRadius_pos (ht n)).le
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa only [r,mul_zero] using (tendsto_crossoverCompactMovingLogRadius_zero t ht₀).const_mul C₀
  have hTime' : Tendsto (fun n ↦ (((l n+1:ℕ):ℝ))*t n) atTop (𝓝 T) := by
    simpa only [Nat.cast_add,Nat.cast_one] using hTime
  have hClock : Tendsto (fun n ↦ (l n+1:ℝ)*(ρ n)^3) atTop (𝓝 0) := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      tendsto_crossoverCompactMovingLogRadius_cube_zero (fun n ↦ l n+1) t ht ht₀ hTime'
  let K := (k+1:ℝ)*(1+A)*A*C₀^3
  have hSmall : ∀ᶠ n in atTop,(l n+1:ℝ)*((k+1:ℝ)*((r n+A*r n)*(A*(r n)^2)))≤ε := by
    have h := (hClock.const_mul K).eventually_le_const (by simpa only [mul_zero] using hε)
    refine h.mono fun n hn ↦ (show (l n+1:ℝ)*((k+1:ℝ)*((r n+A*r n)*(A*(r n)^2)))=
      K*((l n+1:ℝ)*(ρ n)^3) by unfold K r; ring).trans_le hn
  have hTail := tendsto_measureReal_crossoverCompactBridge_maxLog_of_moments
    (k+1) hT l t ht ht₀ hTime hl ζ hD hMom
  let : ∀ n,IsProbabilityMeasure (ν n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge _ (ht n) _
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ hTail
  filter_upwards [hq,hTr,hMem,hr.eventually_le_const hδ,hSmall] with n hqn htn hmn hrn hsn
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro x ⟨d,hd⟩
  by_contra hx
  have hSup (i : J[l n]) : ‖ζ (x i)‖≤ρ n := le_of_not_gt fun hi ↦ hx ⟨i,hi⟩
  have hX (i : J[l n]) : ‖X n x i‖≤r n := by
    have hm := ginibreGeometricMemory_le_const (finRotate (l n+1)).symm hb hb'
      (fun j ↦ ‖ζ (x j)‖) (fun _ ↦ norm_nonneg _) hSup i
    exact (hmn x i).trans ((mul_le_mul_of_nonneg_left hm hC).trans_eq
      (by unfold r C₀; ring))
  have hInverse := hInv (l n) (q n) hqn (X n x) (r n) hX hrn
  dsimp only at hInverse
  rw [htn x] at hInverse
  have hY : ∀ i,‖Y n x i‖≤A*r n := hInverse.1
  have hDiff : ∀ i,‖X n x i-Y n x i‖≤A*(r n)^2 := hInverse.2.2.1
  exact hd.not_ge ((norm_sub_crossoverBulkCompactTraceLag_le_of_bounds
    (X n x) (Y n x) (mul_nonneg hA.le (hr₀ n)) (mul_nonneg hA.le (sq_nonneg _)) hX hY hDiff d).trans hsn)

end NHBandPoisson
