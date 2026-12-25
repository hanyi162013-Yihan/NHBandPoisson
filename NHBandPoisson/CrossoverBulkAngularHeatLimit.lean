module

public import NHBandPoisson.CrossoverBulkCompactTraceEnergy
public import NHBandPoisson.CrossoverBulkCompactTraceLimit

/-! The compact quadratic contribution converges under the bulk
spectral heat bridge after inverse filtering its Hermitian logs. -/

@[expose] public noncomputable section

open Filter MeasureTheory Matrix
open scoped Topology Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "G" => ComplexUnitary (Fin (k+1))
local notation "M" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "Block" => GinibreSpecialLinearBlocks M

set_option maxHeartbeats 6600000 in
theorem exists_tendsto_integral_norm_crossoverBulkPhysicalCompactTrace_heat
    {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1)
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀))
    (hA : δ≤1-‖a₀‖^2) (hBulk : ∀ᶠ n in atTop,δ≤1-‖a n‖^2)
    {r s T : ℝ} (hr : 0<r) (hs : 0<s) (hT : 0<T)
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop)
    (t : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T))
    (R V : ∀ n,(Fin (l n+1)→G)→Fin (l n+1)→M)
    (A B : ∀ n,(Fin (l n+1)→G)→Fin (l n+1)→Block) :
    ∃ (ε : ℝ) (ζ : G→M) (C : ℂ) (D : ℝ), 0<ε ∧ ε≤r ∧ Measurable ζ ∧ 0≤D ∧
      (∀ u,ζ u⁻¹= -ζ u) ∧ (∀ u,(ζ u).IsHermitian) ∧
      (∀ u,ginibreAngularStepEnergy u<ε → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ u,ε≤ginibreAngularStepEnergy u → ζ u=0) ∧ (∀ u,‖ζ u‖≤s) ∧
      let ν n := ginibreSpectralHeatBridge (k+1) (t n) (l n)
      let Y (n : ℕ) (x : Fin (l n+1)→G) := crossoverBulkAngularFilteredLog (‖a n‖^2) ζ x
      (∀ᶠ n in atTop,Integrable (fun x ↦ ∑ i,(Y n x i).trace.re^2) (ν n) ∧
        (∫ x,∑ i,(Y n x i).trace.re^2 ∂ν n)≤D) ∧
      Tendsto (fun n ↦ ∫ x,‖crossoverBulkPhysicalCompactTrace (a n) (R n x) (V n x) (Y n x)
        (A n x) (B n x)-C‖ ∂ν n) atTop (𝓝 0) := by
  let q (n : ℕ) := ‖a n‖^2
  let q₀ := ‖a₀‖^2
  have hq : Tendsto q atTop (𝓝 q₀) := ha.norm.pow 2
  have hq₀ : 0≤q₀ := sq_nonneg _
  have hq₀' : q₀≤1-δ := by unfold q₀; linarith only [hA]
  have hB' : ∀ᶠ n in atTop,0≤q n ∧ q n≤1-δ :=
    hBulk.mono fun n hn ↦ ⟨sq_nonneg _,by unfold q; linarith only [hn]⟩
  obtain ⟨ε,ζ,D,hε,hεr,hζ,hD,hOdd,hHerm,hLog,hZero,hNorm,hMom,hLag⟩ :=
    exists_tendsto_integral_norm_crossoverBulkAngularHeatTraceLag (k:=k) hδ hδ₁ hq₀ hq₀' q hq hB'
      hr hs hT l hl t ht ht₀ hTime
  let ν n := ginibreSpectralHeatBridge (k+1) (t n) (l n)
  let : ∀ n, IsProbabilityMeasure (ν n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge (k+1) (ht n) _
  let Y (n : ℕ) (x : Fin (l n+1)→G) := crossoverBulkAngularFilteredLog (q n) ζ x
  let z := (2*(1-q₀)/3)*(T*(k+1:ℝ)^2)
  let M₀ := |z| * |crossoverScalarInfiniteVariance q₀|
  let H₀ (j : ℤ) : ℂ := ((z*(crossoverScalarARParameter q₀^j.natAbs*crossoverScalarInfiniteVariance q₀):ℝ):ℂ)
  have hNorm₀ : ∀ j,‖H₀ j‖≤M₀ := by
    intro j
    obtain ⟨_,hAR,_,_⟩ := crossoverScalarAR_coefficients hq₀ hδ hδ₁ hq₀'
    have hAR' : |crossoverScalarARParameter q₀|≤1 := hAR.trans (by linarith)
    simp only [H₀,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_pow,M₀]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _)
      (pow_le_one₀ (abs_nonneg _) hAR')) (abs_nonneg _)
  have hY (n : ℕ) (x : Fin (l n+1)→G) (i : Fin (l n+1)) : (Y n x i).IsHermitian :=
    isHermitian_crossoverBulkAngularFilteredLog _ ζ hHerm x i
  obtain ⟨C,hC⟩ := exists_tendsto_integral_norm_crossoverBulkPhysicalCompactTrace hδ hδ₁ a a₀ ha hA hBulk
    ν l hl Y R V A B hY hD hMom H₀ (show 0≤M₀ by unfold M₀; positivity) hNorm₀ hLag
  refine ⟨ε,ζ,C,(k+1:ℝ)*D,hε,hεr,hζ,by positivity,hOdd,hHerm,hLog,hZero,hNorm,?_,hC⟩
  filter_upwards [hMom] with n hn
  exact integrable_and_integral_sum_sq_trace_re_le_of_compactLag (ν n) (Y n)
    (measurable_crossoverBulkAngularFilteredLog (q n) ζ hζ) (hY n) (hn 0)

end NHBandPoisson
