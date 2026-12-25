module

public import NHBandPoisson.CrossoverBulkPositiveCoordinateReadout
public import NHBandPoisson.CrossoverBulkGaussianQuadraticReference

/-! Each positive-frame bilinear stencil in the Gaussian reference
has its stationary covariance mean at every fixed cyclic lag. -/

@[expose] public noncomputable section

open Filter MeasureTheory Matrix ProbabilityTheory
open scoped Topology Fin.CommRing Fin.IntCast

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J[" l "]" => Fin (l+1)
local notation "J" => J[l]
local notation "F" => Fin (k+1)
local notation "I" => (F×F)
local notation "A" => (Fin 3×I)
local notation "D" => (A→ℝ)
local notation "B" => (D→ₗ[ℝ] D→ₗ[ℝ] ℂ)

def crossoverBulkPositiveBilinearCoordinateLag (Q : B) (w : ℕ→ℝ) (W : ℝ)
    (d : J) (x : J×I→ℝ) : ℂ :=
  let Y := crossoverFilteredCoordinate (finRotate (l+1)).symm (Finset.range (l+1)) w x
  (∑ i,Q (crossoverBulkPositiveCoordinatePatch Y i) (crossoverBulkPositiveCoordinatePatch Y (i+d)))/(W:ℂ)

def crossoverBulkPositiveBilinearCoordinateLagMean (Q : B) (q τ : ℝ) (d : ℤ) : ℂ :=
  ∑ p : A×A,Q (Pi.single p.1 1) (Pi.single p.2 1) *
    (if p.1.2=p.2.2 then
      ((τ*((crossoverScalarARParameter q)^(d+crossoverBulkTraceStencilOffset p.2.1-
        crossoverBulkTraceStencilOffset p.1.1).natAbs*crossoverScalarInfiniteVariance q):ℝ):ℂ) else 0)

private theorem crossoverBulkGaussianCoordinateLag_eq_addShifted (w : ℕ→ℝ) (W : ℝ)
    (s t : J) (u v : I) (x : J×I→ℝ) :
    let Y := crossoverFilteredCoordinate (finRotate (l+1)).symm (Finset.range (l+1)) w x
    ((∑ i : J,Y (i+s) u*Y (i+t) v)/W)=
      crossoverBulkGaussianCoordinateLag w W (t-s) u v x := by
  intro Y
  change (∑ i : J,Y (i+s) u*Y (i+t) v)/W=(∑ i : J,Y i u*Y (i+(t-s)) v)/W
  congr 1
  rw [← Equiv.sum_comp (Equiv.addRight (-s)) (fun i : J ↦ Y (i+s) u*Y (i+t) v)]
  simp only [Equiv.coe_addRight,show ∀ i : J,i+ -s+s=i by intro i; abel,
    show ∀ i : J,i+ -s+t=i+(t-s) by intro i; abel]

set_option maxHeartbeats 4500000 in
theorem crossoverBulkPositiveBilinearCoordinateLag_eq_sum (Q : B) (w : ℕ→ℝ) (W : ℝ)
    (d : J) (x : J×I→ℝ) :
    crossoverBulkPositiveBilinearCoordinateLag Q w W d x=
      ∑ p : A×A,Q (Pi.single p.1 1) (Pi.single p.2 1)*
        (crossoverBulkGaussianCoordinateLag w W
          (d+Int.cast (crossoverBulkTraceStencilOffset p.2.1)-Int.cast (crossoverBulkTraceStencilOffset p.1.1))
          p.1.2 p.2.2 x:ℝ) := by
  let Y := crossoverFilteredCoordinate (finRotate (l+1)).symm (Finset.range (l+1)) w x
  let g (i : J) (p : A×A) := Y (i+Int.cast (crossoverBulkTraceStencilOffset p.1.1)) p.1.2*
    Y (i+d+Int.cast (crossoverBulkTraceStencilOffset p.2.1)) p.2.2
  let B₀ (p : A×A) := Q (Pi.single p.1 1) (Pi.single p.2 1)
  have h (i : J) : Q (crossoverBulkPositiveCoordinatePatch Y i) (crossoverBulkPositiveCoordinatePatch Y (i+d))=
      ∑ p : A×A,B₀ p*(g i p:ℂ) := by
    rw [sum_smul_bilinear_pi_single]
    conv_rhs => rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ mul_comm (g i (p,q):ℂ) (B₀ (p,q))
  unfold crossoverBulkPositiveBilinearCoordinateLag
  change (∑ i : J,Q (crossoverBulkPositiveCoordinatePatch Y i) (crossoverBulkPositiveCoordinatePatch Y (i+d)))/_=_
  simp only [h]
  rw [Finset.sum_comm,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro p _
  rw [← Finset.mul_sum,mul_div_assoc,← Complex.ofReal_sum,← Complex.ofReal_div]
  change B₀ p*(((∑ i : J,g i p)/W:ℝ):ℂ)=_
  apply congrArg (fun z : ℝ ↦ B₀ p*(z:ℂ))
  have hAssoc (i : J) : i+d+Int.cast (crossoverBulkTraceStencilOffset p.2.1)=
      i+(d+Int.cast (crossoverBulkTraceStencilOffset p.2.1)) := add_assoc _ _ _
  simp only [g,hAssoc]
  exact crossoverBulkGaussianCoordinateLag_eq_addShifted w W _ _ p.1.2 p.2.2 x

set_option maxHeartbeats 5200000 in
theorem tendsto_integral_norm_crossoverBulkPositiveBilinearCoordinateLag
    {δ q₀ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hq₀ : 0≤q₀) (hq₀' : q₀≤1-δ)
    (q W : ℕ→ℝ) (hq : Tendsto q atTop (𝓝 q₀)) (hW : Tendsto W atTop atTop)
    (hBulk : ∀ᶠ n in atTop,0≤q n ∧ q n≤1-δ)
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop)
    (hτ : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/W n) atTop (𝓝 τ))
    (Q : B) (d : ℤ) :
    let μ (n : ℕ) := Measure.pi (fun _ : J[l n]×I ↦ gaussianReal 0 1)
    let w (n : ℕ) := crossoverPinnedScalarFilter (l n+1) (crossoverScalarARWeight (q n) (l n+1))
    Tendsto (fun n ↦ ∫ x,‖crossoverBulkPositiveBilinearCoordinateLag Q (w n) (W n) (Int.cast d) x-
      crossoverBulkPositiveBilinearCoordinateLagMean Q q₀ τ d‖ ∂μ n) atTop (𝓝 0) := by
  intro μ w
  let s (p : A×A) := crossoverBulkTraceStencilOffset p.1.1
  let t (p : A×A) := d+crossoverBulkTraceStencilOffset p.2.1
  let c (p : A×A) := Q (Pi.single p.1 1) (Pi.single p.2 1)
  have h := tendsto_integral_norm_crossoverBulkGaussianQuadraticCombination_sub hδ hδ₁ hq₀ hq₀'
    q W hq hW hBulk l hl hτ s t (fun p ↦ p.1.2) (fun p ↦ p.2.2) (fun p _ ↦ c p) c
    (fun _ ↦ tendsto_const_nhds)
  refine h.congr fun n ↦ ?_
  apply integral_congr_ae
  filter_upwards with x
  rw [crossoverBulkPositiveBilinearCoordinateLag_eq_sum]
  have hShift (p : A×A) := crossoverBulkGaussianCoordinateLag_eq_shifted (l:=l n) (w n) (W n)
    (s p) (t p) p.1.2 p.2.2 x
  simp only [← Int.cast_add,← Int.cast_sub]
  simp only [s,t] at hShift
  simp only [← hShift,Int.cast_add,c,crossoverBulkPositiveBilinearCoordinateLagMean,s,t]
  congr 2
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : p.1.2=p.2.2 <;> simp [hp]

theorem integrable_and_integral_norm_crossoverBulkPositiveBilinearCoordinateLag_le
    (Q : B) (w : ℕ→ℝ) {W A₀ E : ℝ} (hW : 1≤W) (hA : (∑ j ∈ Finset.range (l+1),|w j|)≤A₀)
    (hE : ((l+1:ℕ):ℝ)/W≤E) (d : J) :
    let μ := Measure.pi (fun _ : J×I ↦ gaussianReal 0 1)
    let C := Real.sqrt (E*crossoverCyclicMonomialVarianceBound 2*A₀^4)+E*A₀^2
    Integrable (crossoverBulkPositiveBilinearCoordinateLag Q w W d) μ ∧
      (∫ x,‖crossoverBulkPositiveBilinearCoordinateLag Q w W d x‖ ∂μ)≤
        (∑ p : A×A,‖Q (Pi.single p.1 1) (Pi.single p.2 1)‖)*C := by
  intro μ C
  let u (p : A×A) := d+Int.cast (crossoverBulkTraceStencilOffset p.2.1)-
    Int.cast (crossoverBulkTraceStencilOffset p.1.1)
  let X (p : A×A) := crossoverBulkGaussianCoordinateLag w W (u p) p.1.2 p.2.2
  let b (p : A×A) := Q (Pi.single p.1 1) (Pi.single p.2 1)
  have hX (p : A×A) : Integrable (X p) μ :=
    (integrable_and_integral_abs_crossoverBulkGaussianCoordinateLag_le w W _ _ _).1
  have hU : ∀ x,crossoverBulkPositiveBilinearCoordinateLag Q w W d x=
      ∑ p,b p*(X p x:ℂ) := crossoverBulkPositiveBilinearCoordinateLag_eq_sum Q w W d
  have hI : Integrable (fun x ↦ ∑ p,b p*(X p x:ℂ)) μ :=
    integrable_finsetSum _ fun p _ ↦ ((hX p).ofReal (𝕜:=ℂ)).const_mul _
  change Integrable (fun x ↦ crossoverBulkPositiveBilinearCoordinateLag Q w W d x) μ ∧ _
  simp only [hU]
  refine ⟨hI,?_⟩
  have hDom : Integrable (fun x ↦ ∑ p,‖b p‖*|X p x|) μ :=
    integrable_finsetSum _ fun p _ ↦ (hX p).norm.const_mul _
  refine (integral_mono hI.norm hDom (fun x ↦ ?_)).trans ?_
  · simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs] using norm_sum_le Finset.univ
      (fun p ↦ b p*(X p x:ℂ))
  · have hTerm (p : A×A) : Integrable (fun x ↦ ‖b p‖*|X p x|) μ := by
      simpa only [Real.norm_eq_abs] using (hX p).norm.const_mul ‖b p‖
    rw [integral_finsetSum _ (fun p _ ↦ hTerm p)]
    simp only [integral_const_mul]
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left
      (integral_abs_crossoverBulkGaussianCoordinateLag_le_of_bounds w hW hA hE (u p) p.1.2 p.2.2) (norm_nonneg _)

theorem norm_crossoverBulkPositiveBilinearCoordinateLagMean_le
    (Q : B) {q τ : ℝ} (hAR : |crossoverScalarARParameter q|≤1) (d : ℤ) :
    ‖crossoverBulkPositiveBilinearCoordinateLagMean Q q τ d‖≤
      (∑ p : A×A,‖Q (Pi.single p.1 1) (Pi.single p.2 1)‖)*(|τ| * |crossoverScalarInfiniteVariance q|) := by
  apply (norm_sum_le _ _).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro p _
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  split_ifs
  · simp only [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_pow]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _)
      (pow_le_one₀ (abs_nonneg _) hAR)) (abs_nonneg _)
  · simp only [norm_zero]
    positivity

end NHBandPoisson
