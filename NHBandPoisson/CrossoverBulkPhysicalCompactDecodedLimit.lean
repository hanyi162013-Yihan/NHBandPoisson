module

public import NHBandPoisson.CrossoverBulkAngularDecodedMean
public import NHBandPoisson.CrossoverBulkAngularHeatLimit
public import NHBandPoisson.CrossoverBulkCompactTraceEnergy
public import NHBandPoisson.CrossoverBulkCompactTraceIntegrable

/-! The physical pure angular trace has a constant mean limit on
the nonlinear decoded heat chart with left-trivialized increments. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology ENNReal Matrix.Norms.Operator Fin.CommRing Fin.IntCast

namespace NHBandPoisson

variable {k : ℕ}
local notation "J[" l "]" => Fin (l+1)
local notation "G" => ComplexUnitary (Fin (k+1))
local notation "M" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "V[" l "]" => (J[l]×(Fin (k+1)×Fin (k+1))→ℝ)
local notation "Block" => GinibreSpecialLinearBlocks M

set_option maxHeartbeats 10500000 in
theorem exists_tendsto_integral_norm_crossoverBulkPhysicalCompactTrace_decoded_with_moments
    {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1)
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀))
    (hA : δ≤1-‖a₀‖^2) (hBulk : ∀ n,δ≤1-‖a n‖^2)
    {e s T : ℝ} (he : 0<e) (hs : 0<s) (hT : 0<T)
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop)
    (t : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T))
    (anchor : ∀ n,(J[l n]→G)→G) (hAnchor : ∀ n,Measurable (anchor n))
    (R W : ∀ n,(J[l n]→G)→J[l n]→M)
    (A B : ∀ n,(J[l n]→G)→J[l n]→Block) :
    ∃ (ε : ℝ) (ζ : G→M) (Z : ∀ n,(J[l n]→G)→V[l n]) (b C D : ℝ) (c : ℂ),
      0<ε ∧ ε≤e ∧ Measurable ζ ∧ (∀ n,Measurable (Z n)) ∧ 0≤b ∧ b<1 ∧ 0<C ∧ 0≤D ∧
      (∀ u,(ζ u).IsHermitian) ∧
      (∀ u,ginibreAngularStepEnergy u<ε → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ u,ε≤ginibreAngularStepEnergy u → ζ u=0) ∧ (∀ u,‖ζ u‖≤s) ∧
      (∀ p : ℕ,0<p → ∃ D>0,∀ v : ℝ,0<v → v≤1 →
        let η := (complexUnitaryHaar (Fin (k+1))).withDensity (ginibreSpectralHeatKernel (k+1) v)
        MemLp ζ (p:ℝ≥0∞) η ∧ eLpNorm ζ (p:ℝ≥0∞) η≤ENNReal.ofReal (D*Real.sqrt v)) ∧
      (∀ n x,let w := ginibreAngularIncrementWeight (‖a n‖^2)
        ginibreCyclicCoordinateTransfer (finRotate (l n+1)).symm w (1-w) (Z n x)=
          ginibreCyclicCoordinateEncode (ζ ∘ x)) ∧
      (∀ n x i,‖ginibreCyclicCoordinateMatrix (Z n x) i‖≤
        C*ginibreGeometricMemory (finRotate (l n+1)).symm b (fun j ↦ ‖ζ (x j)‖) i) ∧
      let ν n := ginibreSpectralHeatBridge (k+1) (t n) (l n)
      let Y n (x : J[l n]→G) := crossoverCenterPhysicalAngularLog (anchor n x) (Z n x)
      Tendsto (fun n ↦ (ν n).real {x | ginibreOrderedFinProduct
        (crossoverCompactDecodedChartIncrements (Z n x))≠1}) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop,Integrable (fun x ↦ ∑ i,(Y n x i).trace.re^2) (ν n) ∧
        (∫ x,∑ i,(Y n x i).trace.re^2 ∂ν n)≤D) ∧
      (∀ᶠ n in atTop,Integrable (fun x ↦ crossoverBulkPhysicalCompactTrace (a n) (R n x) (W n x) (Y n x)
        (A n x) (B n x)) (ν n)) ∧
      Tendsto (fun n ↦ ∫ x,‖crossoverBulkPhysicalCompactTrace (a n) (R n x) (W n x) (Y n x)
        (A n x) (B n x)-c‖ ∂ν n) atTop (𝓝 0) := by
  let q n := ‖a n‖^2
  let q₀ := ‖a₀‖^2
  have hq : Tendsto q atTop (𝓝 q₀) := ha.norm.pow 2
  have hq₀' : q₀≤1-δ := by unfold q₀; linarith
  have hRange n : 0≤q n ∧ q n≤1-δ := ⟨sq_nonneg _,by unfold q; linarith [hBulk n]⟩
  obtain ⟨ε,ζ,Z,b,C,B₀,hε,hεe,hζ,hZ,hb,hb',hC,hB₀,_,hHerm,hExp,hZero,hNorm,hMom,hTr,hTr',hMem,_,hClosed,hBound,hLag⟩ :=
    exists_crossoverBulkAngularDecodedReference (k:=k) hδ hδ₁ (sq_nonneg _) hq₀'
      q hq hRange hT he hs l hl t ht ht₀ hTime
  obtain ⟨D₄,hD₄,hMom₄⟩ := hMom 4 (by decide)
  obtain ⟨D₄₀,hD₄₀,hMom₄₀⟩ := hMom 40 (by decide)
  let ν n := ginibreSpectralHeatBridge (k+1) (t n) (l n)
  let : ∀ n,IsProbabilityMeasure (ν n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge _ (ht n) _
  let Y n (x : J[l n]→G) := crossoverCenterPhysicalAngularLog (anchor n x) (Z n x)
  let U n (x : J[l n]→G) := crossoverBulkAngularFilteredLog (q n) ζ x
  have hY n : Measurable (Y n) := by
    let g (p : G×V[l n]) := crossoverCenterPhysicalAngularLog p.1 p.2
    have hg : Measurable g := measurable_crossoverCenterPhysicalAngularLog (k:=k) (l:=l n)
    let u (x : J[l n]→G) : G×V[l n] := (anchor n x,Z n x)
    have hu : Measurable u := (hAnchor n).prodMk (hZ n)
    change Measurable (g ∘ u)
    exact hg.comp hu
  have hYh n x i : (Y n x i).IsHermitian := isHermitian_crossoverCenterPhysicalAngularLog _ _ _
  obtain ⟨⟨D,hD,hYBound⟩,hDiff⟩ := tendsto_integral_norm_crossoverBulkDecodedLeftLag_sub
    hδ hδ₁ hT hb hb' hC q (.of_forall hRange) l hl t ht ht₀ hTime ζ hζ hD₄.le hD₄₀.le hMom₄ hMom₄₀
    Z hZ anchor hAnchor (.of_forall hTr') (.of_forall hMem) hClosed
  let g := (2*(1-q₀)/3)*(T*(k+1:ℝ)^2)
  let H₀ (j : ℤ) : ℂ := ((g*(crossoverScalarARParameter q₀^j.natAbs*crossoverScalarInfiniteVariance q₀):ℝ):ℂ)
  let P := |g| * |crossoverScalarInfiniteVariance q₀|
  have hP : 0≤P := by unfold P; positivity
  have hH₀ (j : ℤ) : ‖H₀ j‖≤P := by
    obtain ⟨_,hAR,_,_⟩ := crossoverScalarAR_coefficients (sq_nonneg ‖a₀‖) hδ hδ₁ hq₀'
    have hAR' : |crossoverScalarARParameter q₀|≤1 := hAR.trans (by linarith)
    simp only [H₀,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_pow,P]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _)
      (pow_le_one₀ (abs_nonneg _) hAR')) (abs_nonneg _)
  have hLimit (j : ℤ) : Tendsto (fun n ↦ ∫ x,‖crossoverBulkCompactTraceLag (Y n x) (Int.cast j)-H₀ j‖ ∂ν n)
      atTop (𝓝 0) := by
    let F n (x : J[l n]→G) := crossoverBulkCompactTraceLag (Y n x) (Int.cast j)
    let G₀ n (x : J[l n]→G) := crossoverBulkCompactTraceLag (U n x) (Int.cast j)
    have h := (hDiff j).add (hLag j)
    simp only [add_zero] at h
    refine squeeze_zero' (.of_forall fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) ?_ h
    filter_upwards [hYBound,hBound] with n hn hm
    have hIF : Integrable (F n) (ν n) := (hn _).1
    have hIG : Integrable (G₀ n) (ν n) := (hm _).1
    change (∫ x,‖F n x-H₀ j‖ ∂ν n)≤(∫ x,‖F n x-G₀ n x‖ ∂ν n)+(∫ x,‖G₀ n x-H₀ j‖ ∂ν n)
    have hLeft : Integrable (fun x ↦ ‖F n x-G₀ n x‖) (ν n) := (hIF.sub hIG).norm
    have hRight : Integrable (fun x ↦ ‖G₀ n x-H₀ j‖) (ν n) := (hIG.sub (integrable_const _)).norm
    refine (integral_mono (hIF.sub (integrable_const (H₀ j))).norm (hLeft.add hRight)
      (fun x ↦ norm_sub_le_norm_sub_add_norm_sub (F n x) (G₀ n x) (H₀ j))).trans_eq ?_
    exact integral_add hLeft hRight
  obtain ⟨c,hc⟩ := exists_tendsto_integral_norm_crossoverBulkPhysicalCompactTrace hδ hδ₁ a a₀ ha
    hA (.of_forall hBulk) ν l hl Y R W A B hYh hD hYBound H₀ hP hH₀ hLimit
  refine ⟨ε,ζ,Z,b,C+1,(k+1:ℝ)*D,c,hε,hεe,hζ,hZ,hb,hb',by positivity,by positivity,
    hHerm,hExp,hZero,hNorm,hMom,hTr,?_,hClosed,?_,?_,hc⟩
  · intro n x i
    exact (hMem n x i).trans (mul_le_mul_of_nonneg_right (by linarith)
      (ginibreGeometricMemory_nonneg _ hb _ (fun _ ↦ norm_nonneg _) i))
  · filter_upwards [hYBound] with n hn
    exact integrable_and_integral_sum_sq_trace_re_le_of_compactLag (ν n) (Y n) (hY n) (hYh n) (hn 0)
  · filter_upwards [hYBound] with n hn
    have hInv := (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le (l n) (a n)
      hδ (hBulk n)).1
    exact integrable_crossoverBulkPhysicalCompactTrace_of_lags (ν n) (a n) hInv (R n) (W n) (Y n)
      (A n) (B n) (hYh n) (fun j ↦ (hn j).1)

theorem exists_tendsto_integral_norm_crossoverBulkPhysicalCompactTrace_decoded
    {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1)
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀))
    (hA : δ≤1-‖a₀‖^2) (hBulk : ∀ n,δ≤1-‖a n‖^2)
    {e s T : ℝ} (he : 0<e) (hs : 0<s) (hT : 0<T)
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop)
    (t : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T))
    (anchor : ∀ n,(J[l n]→G)→G) (hAnchor : ∀ n,Measurable (anchor n))
    (R W : ∀ n,(J[l n]→G)→J[l n]→M)
    (A B : ∀ n,(J[l n]→G)→J[l n]→Block) :
    ∃ (ε : ℝ) (ζ : G→M) (Z : ∀ n,(J[l n]→G)→V[l n]) (b C D : ℝ) (c : ℂ),
      0<ε ∧ ε≤e ∧ Measurable ζ ∧ (∀ n,Measurable (Z n)) ∧ 0≤b ∧ b<1 ∧ 0<C ∧ 0≤D ∧
      (∀ u,(ζ u).IsHermitian) ∧
      (∀ u,ginibreAngularStepEnergy u<ε → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ u,ε≤ginibreAngularStepEnergy u → ζ u=0) ∧ (∀ u,‖ζ u‖≤s) ∧
      (∀ n x,let w := ginibreAngularIncrementWeight (‖a n‖^2)
        ginibreCyclicCoordinateTransfer (finRotate (l n+1)).symm w (1-w) (Z n x)=
          ginibreCyclicCoordinateEncode (ζ ∘ x)) ∧
      (∀ n x i,‖ginibreCyclicCoordinateMatrix (Z n x) i‖≤
        C*ginibreGeometricMemory (finRotate (l n+1)).symm b (fun j ↦ ‖ζ (x j)‖) i) ∧
      let ν n := ginibreSpectralHeatBridge (k+1) (t n) (l n)
      let Y n (x : J[l n]→G) := crossoverCenterPhysicalAngularLog (anchor n x) (Z n x)
      Tendsto (fun n ↦ (ν n).real {x | ginibreOrderedFinProduct
        (crossoverCompactDecodedChartIncrements (Z n x))≠1}) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop,Integrable (fun x ↦ ∑ i,(Y n x i).trace.re^2) (ν n) ∧
        (∫ x,∑ i,(Y n x i).trace.re^2 ∂ν n)≤D) ∧
      (∀ᶠ n in atTop,Integrable (fun x ↦ crossoverBulkPhysicalCompactTrace (a n) (R n x) (W n x) (Y n x)
        (A n x) (B n x)) (ν n)) ∧
      Tendsto (fun n ↦ ∫ x,‖crossoverBulkPhysicalCompactTrace (a n) (R n x) (W n x) (Y n x)
        (A n x) (B n x)-c‖ ∂ν n) atTop (𝓝 0) := by
  obtain ⟨ε,ζ,Z,b,C,D,c,hε,hεe,hζ,hZ,hb,hb',hC,hD,hHerm,hExp,hZero,hNorm,_,hTr,hMem,hLimit⟩ :=
    exists_tendsto_integral_norm_crossoverBulkPhysicalCompactTrace_decoded_with_moments (k:=k)
      hδ hδ₁ a a₀ ha hA hBulk he hs hT l hl t ht ht₀ hTime anchor hAnchor R W A B
  exact ⟨ε,ζ,Z,b,C,D,c,hε,hεe,hζ,hZ,hb,hb',hC,hD,hHerm,hExp,hZero,hNorm,hTr,hMem,hLimit⟩

end NHBandPoisson
