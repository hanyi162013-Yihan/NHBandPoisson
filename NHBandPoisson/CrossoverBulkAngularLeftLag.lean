module

public import NHBandPoisson.CrossoverBulkAngularDecodedLag
public import NHBandPoisson.CrossoverBulkCompactLagFourthEnergy
public import NHBandPoisson.CrossoverCenterPhysicalLeftDeterminantLimit
public import NHBandPoisson.CrossoverCenterPhysicalSampledComparison

/-! The genuine left logarithms on the decoded unitary loop have the
same fixed-lag averages as the decoded right logarithms. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory
open scoped BigOperators Topology ENNReal Matrix.Norms.L2Operator Fin.CommRing Fin.IntCast

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J[" l "]" => Fin (l+1)
local notation "G" => ComplexUnitary (Fin (k+1))
local notation "M" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "V[" l "]" => (J[l]×(Fin (k+1)×Fin (k+1))→ℝ)

theorem norm_sub_crossoverBulkCompactTraceLag_leftLog_le
    (a : G) (Z : V[l]) (hClosed : ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements Z)=1)
    {r : ℝ} (hr : 0≤r) (hr₁ : r≤1) (hY : ∀ i,‖ginibreCyclicCoordinateMatrix Z i‖≤r) (j : ℤ) :
    let Y := ginibreCyclicCoordinateMatrix Z
    ‖crossoverBulkCompactTraceLag (crossoverCenterPhysicalAngularLog a Z) (Int.cast j)-
      crossoverBulkCompactTraceLag Y (Int.cast j)‖≤
      (2*(k+1:ℝ)*(j.natAbs:ℝ)*(Real.exp 1+2))*(l+1:ℝ)*r^3 := by
  intro Y
  let γ := crossoverCompactDecodedChartIncrements Z
  let u := ginibreClosedHeightReadout a γ
  let C := Real.exp 1+2
  have hC : 0≤C := by unfold C; positivity
  have hStep (i : J[l]) : ‖(u (finRotate (l+1) i)).val-(u i).val‖≤C*r := by
    rw [show u=ginibreClosedHeightReadout a γ from rfl,norm_ginibreClosedHeightReadout_rotate_sub a γ hClosed i]
    have hNorm : ‖Complex.I • Y i‖=‖Y i‖ := by rw [norm_smul,Complex.norm_I,one_mul]
    have h₁ : ‖Complex.I • Y i‖≤1 := by rw [hNorm]; exact (hY i).trans hr₁
    change ‖ginibreMatrixExponential (Complex.I • Y i)-1‖≤C*r
    refine (norm_ginibreMatrixExponential_sub_one_le_l2 _ h₁).trans ?_
    rw [hNorm]
    exact mul_le_mul_of_nonneg_left (hY i) hC
  have h := norm_sub_crossoverBulkCompactTraceLag_siteConjugate_int_le u Y (mul_nonneg hC hr) hStep j
  have hEq (i : J[l]) : (u i).val*Y i*(u i).valᴴ=crossoverCenterPhysicalAngularLog a Z i := rfl
  simp only [hEq] at h
  have hE : (∑ i,‖Y i‖^2)≤(l+1:ℝ)*r^2 :=
    (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hY i) 2).trans_eq (by simp [nsmul_eq_mul])
  refine h.trans ((mul_le_mul_of_nonneg_left hE (by positivity)).trans_eq ?_)
  unfold C
  ring

set_option maxHeartbeats 5400000 in
theorem tendsto_measureReal_crossoverBulkCompactTraceLag_leftLog_sub
    {T b C : ℝ} (hT : 0<T) (hb : 0≤b) (hb' : b<1) (hC : 0≤C)
    (l : ℕ→ℕ) (t : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T)) (hl : Tendsto l atTop atTop)
    (ζ : G→M) {D : ℝ} (hD : 0≤D)
    (hMom : open scoped Matrix.Norms.Operator in
      ∀ v : ℝ, 0<v → v≤1 →
        let η := (complexUnitaryHaar (Fin (k+1))).withDensity (ginibreSpectralHeatKernel (k+1) v)
        MemLp ζ 40 η ∧ eLpNorm ζ 40 η≤ENNReal.ofReal (D*Real.sqrt v))
    (Z : ∀ n,(J[l n]→G)→V[l n]) (a : ∀ n,(J[l n]→G)→G)
    (hMem : ∀ᶠ n in atTop,∀ x i,
      ‖ginibreCyclicCoordinateMatrix (Z n x) i‖≤C*ginibreGeometricMemory (finRotate (l n+1)).symm b
        (fun j ↦ ginibreMatrixOperatorNorm (ζ (x j))) i) :
    let ν n := ginibreSpectralHeatBridge (k+1) (t n) (l n)
    Tendsto (fun n ↦ (ν n).real {x | ginibreOrderedFinProduct
      (crossoverCompactDecodedChartIncrements (Z n x))≠1}) atTop (𝓝 0) →
    ∀ (j : ℤ) (ε : ℝ),0<ε → Tendsto (fun n ↦ (ν n).real {x |
      ε<‖crossoverBulkCompactTraceLag (crossoverCenterPhysicalAngularLog (a n x) (Z n x)) (Int.cast j)-
        crossoverBulkCompactTraceLag (ginibreCyclicCoordinateMatrix (Z n x)) (Int.cast j)‖}) atTop (𝓝 0) := by
  intro ν hClosed j ε hε
  let C₀ := C/(1-b)
  have hC₀ : 0≤C₀ := div_nonneg hC (by linarith)
  let ρ n := crossoverCompactMovingLogRadius (t n)
  let r n := C₀*ρ n
  have hr₀ (n : ℕ) : 0≤r n := mul_nonneg hC₀ (crossoverCompactMovingLogRadius_pos (ht n)).le
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa only [r,mul_zero] using (tendsto_crossoverCompactMovingLogRadius_zero t ht₀).const_mul C₀
  have hTime' : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)*t n) atTop (𝓝 T) := by
    simpa only [Nat.cast_add,Nat.cast_one] using hTime
  have hClock : Tendsto (fun n ↦ (l n+1:ℝ)*(ρ n)^3) atTop (𝓝 0) := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      tendsto_crossoverCompactMovingLogRadius_cube_zero (fun n ↦ l n+1) t ht ht₀ hTime'
  let K := 2*(k+1:ℝ)*(j.natAbs:ℝ)*(Real.exp 1+2)
  have hSmall : ∀ᶠ n in atTop,K*(l n+1:ℝ)*(r n)^3≤ε := by
    have h := (hClock.const_mul (K*C₀^3)).eventually_le_const (by simpa only [mul_zero] using hε)
    refine h.mono fun n hn ↦ (show K*(l n+1:ℝ)*(r n)^3=K*C₀^3*((l n+1:ℝ)*(ρ n)^3)
      by unfold r; ring).trans_le hn
  have hTail := tendsto_measureReal_crossoverCompactBridge_maxLog_of_moments
    (k+1) hT l t ht ht₀ hTime hl ζ hD hMom
  let : ∀ n,IsProbabilityMeasure (ν n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge _ (ht n) _
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ (by
    simpa only [add_zero] using hClosed.add hTail)
  filter_upwards [hMem,hr.eventually_le_const (by norm_num : (0:ℝ)<1),hSmall] with n hmn hrn hsn
  refine (measureReal_mono (s₂:={x | ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements (Z n x))≠1}
    ∪ {x | ∃ i,ρ n<ginibreMatrixOperatorNorm (ζ (x i))}) ?_ (measure_ne_top _ _)).trans
      (measureReal_union_le _ _)
  intro x hx
  by_contra hOut
  have hc : ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements (Z n x))=1 :=
    not_not.mp fun h ↦ hOut (Or.inl h)
  have hSup (i : J[l n]) : ginibreMatrixOperatorNorm (ζ (x i))≤ρ n :=
    le_of_not_gt fun hi ↦ hOut (Or.inr ⟨i,hi⟩)
  have hY (i : J[l n]) : ‖ginibreCyclicCoordinateMatrix (Z n x) i‖≤r n := by
    have hm := ginibreGeometricMemory_le_const (finRotate (l n+1)).symm hb hb'
      (fun j ↦ ginibreMatrixOperatorNorm (ζ (x j))) (fun _ ↦ NNReal.coe_nonneg _) hSup i
    exact (hmn x i).trans ((mul_le_mul_of_nonneg_left hm hC).trans_eq (by unfold r C₀; ring))
  exact (not_lt_of_ge ((norm_sub_crossoverBulkCompactTraceLag_leftLog_le (a n x) (Z n x)
    hc (hr₀ n) hrn hY j).trans hsn)) hx

end NHBandPoisson
