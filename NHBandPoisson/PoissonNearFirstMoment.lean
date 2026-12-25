module

public import NHBandPoisson.PoissonNearPathErrors
public import NHBandPoisson.PoissonFullRangeReduction

/-! From the one-point estimate of Appendix C and the residue comparison
of Section 7.3 to the linear statistic and local mass estimates. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson

/-- Ring part of Proposition C.1, in the range actually used by Step 3. -/
def PoissonNearOnePoint : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ W L : ℕ→ℕ,(∀ n,1≤W n) → (∀ n,4≤L n) →
    Tendsto W atTop atTop → Tendsto (fun n ↦ poissonAspectRoot (W n) (L n)) atTop atTop →
    (∀ n,poissonAspectRoot (W n) (L n)^3≤(W n:ℝ)) →
    TendstoUniformlyOn (fun n z ↦ (finiteRingDensity (W n) (L n) z).toReal)
      (fun _ ↦ Real.pi⁻¹) atTop (bulk δ)

/-- Mean discrepancy of the coupling obtained by deleting only the bonds
between pieces. Centers of the test disks can range over any compact set. -/
def PoissonNearDiskComparison : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ (W L : ℕ→ℕ) (z : ℕ→ℂ),
    (∀ n,1≤W n) → (∀ n,4≤L n) → (∀ n,z n∈bulk δ) →
    Tendsto W atTop atTop → Tendsto (fun n ↦ poissonAspectRoot (W n) (L n)) atTop atTop →
    (∀ n,poissonAspectRoot (W n) (L n)^3≤(W n:ℝ)) →
    ∀ P : ∀ n,OpenPathPartition (L n),
    (∀ᶠ n in atTop,IsPoissonNearPartition (W n) (L n) (P n)) →
    let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
    ∀ R>0,∀ r>0,∀ ε>0,∀ᶠ n in atTop,∀ u : ℂ,‖u‖≤R →
      (∫ A : BandMatrix (W n) (L n),|configurationDiskCount
        (fun j ↦ (s n:ℂ)*(orderedEigenvalues A j-z n)) u r-
        configurationDiskCount ((P n).unfoldedRingLeafEigenvalues (s n) (z n) A) u r|
        ∂matrixLaw (W n) (L n))≤ε

set_option maxHeartbeats 1400000 in
theorem poissonNear_diskMass_of_comparison
    {δ c : ℝ} (hδ : 0<δ) (hδ' : δ<1) (hc : 0<c)
    {W L : ℕ→ℕ} {z : ℕ→ℂ} {s : ℕ→ℝ}
    (hW₀ : ∀ n,0<W n) (hL₀ : ∀ n,0<L n) (hZ : ∀ n,z n∈bulk δ)
    (hS : ∀ n,0<s n) (hS_top : Tendsto s atTop atTop)
    (hSN : ∀ n,c*((W n*L n:ℕ):ℝ)≤s n^2)
    (hGrow : Tendsto W atTop atTop) (P : ∀ n,OpenPathPartition (L n))
    (hSizes : ∀ᶠ n in atTop,IsPoissonNearPartition (W n) (L n) (P n)) :
    let μ n := matrixLaw (W n) (L n)
    let X (n : ℕ) (A : BandMatrix (W n) (L n)) := fun j ↦ (s n:ℂ)*(orderedEigenvalues A j-z n)
    let Y (n : ℕ) (A : BandMatrix (W n) (L n)) := (P n).unfoldedRingLeafEigenvalues (s n) (z n) A
    (∀ R>0,∀ r>0,∀ ε>0,∀ᶠ n in atTop,∀ u : ℂ,‖u‖≤R →
      (∫ A,|configurationDiskCount (X n A) u r-configurationDiskCount (Y n A) u r| ∂μ n)≤ε) →
    ∀ R>0,∃ D≥0,∀ᶠ n in atTop,
      (∫ A,configurationDiskCount (X n A) 0 R+configurationDiskCount (Y n A) 0 R ∂μ n)≤D := by
  intro μ X Y hDiff
  obtain ⟨C,hC,_,_,_,_,M,_,hOpen,_⟩ := exists_poissonDensityAndMultipleHitEstimates hδ hδ'
  let N n := W n*L n
  have hNr₀ n : (0:ℝ)<(N n:ℝ) := by unfold N; exact_mod_cast Nat.mul_pos (hW₀ n) (hL₀ n)
  intro R hR
  let D := C*Real.pi*R^2/c
  have hD : 0≤D := by unfold D; positivity
  refine ⟨1+2*D,by positivity,?_⟩
  filter_upwards [hSizes,hGrow.eventually_ge_atTop M,hDiff R hR R hR 1 zero_lt_one,
    hS_top.eventually_ge_atTop (8*R/δ)] with n hn hm hError hsBig
  have hP := hn.2.1
  have hk := hn.1
  have hw := hW₀ n
  have hRD : (‖(0:ℂ)‖+R)/s n≤δ/8 := by
    simp only [norm_zero,zero_add]
    apply (div_le_iff₀ (hS n)).mpr
    have hBig := (div_le_iff₀ hδ).mp hsBig
    linarith
  have hBulk := unfolded_closedBall_subset_bulk hδ hδ'.le (hS n) (hZ n) hRD
  have hYden (l : (P n).Leaf) : ∀ w∈ball (z n+(0:ℂ)/(s n:ℂ)) (R/s n),
      finiteOpenDensity (W n) ((P n).leafLength l) w≤ENNReal.ofReal C := by
    have hl := (P n).leafLength_ge_of_minimumLength hP l
    intro w hw
    exact hOpen _ _ (hW₀ n) (by omega) w (hBulk (ball_subset_closedBall hw))
  have hY := (P n).integral_unfoldedRingLeafDiskCount_le_density
    ((P n).minimumLength_mono (by omega) hP) (hW₀ n) (hS n) hC (z n) 0 hR.le hYden
  have hY' : (∫ A, configurationDiskCount (Y n A) 0 R ∂μ n)≤D := by
    refine hY.trans ?_
    have hrS : (R/s n)^2≤R^2/(c*(N n:ℝ)) := by
      rw [div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity [hNr₀ n]) (hSN n)
    change (N n:ℝ)*C*(Real.pi*(R/s n)^2)≤D
    calc
      _ ≤ (N n:ℝ)*C*(Real.pi*(R^2/(c*(N n:ℝ)))) := by gcongr
      _ = _ := by unfold D; field_simp [hc.ne',(hNr₀ n).ne']
  let Xc (A : BandMatrix (W n) (L n)) := configurationDiskCount (X n A) 0 R
  let Yc (A : BandMatrix (W n) (L n)) := configurationDiskCount (Y n A) 0 R
  have hXi : Integrable Xc (μ n) :=
    integrable_configurationDiskCount _ (measurable_unfoldedRingEigenvalues (s n) (z n)) 0 R
  have hYi : Integrable Yc (μ n) :=
    integrable_configurationDiskCount _ ((P n).measurable_unfoldedRingLeafEigenvalues (s n) (z n)) 0 R
  have hErr : (∫ A, |Xc A-Yc A| ∂μ n)≤1 := hError 0 (by simpa using hR.le)
  have hAbs : Integrable (fun A ↦ |Xc A-Yc A|) (μ n) := (hXi.sub hYi).abs
  have hY₂ : Integrable (fun A ↦ 2*Yc A) (μ n) := hYi.const_mul _
  change (∫ A, Xc A+Yc A ∂μ n)≤_
  calc
    _ ≤ ∫ A, |Xc A-Yc A|+2*Yc A ∂μ n :=
      integral_mono (hXi.add hYi) (hAbs.add hY₂) (fun A ↦ by
        change Xc A+Yc A ≤ |Xc A-Yc A|+2*Yc A
        linarith [le_abs_self (Xc A-Yc A)])
    _ = (∫ A, |Xc A-Yc A| ∂μ n)+2*(∫ A, Yc A ∂μ n) := by
      rw [integral_add hAbs hY₂,integral_const_mul]
    _ ≤ _ := add_le_add hErr (mul_le_mul_of_nonneg_left hY' (by norm_num))

set_option maxHeartbeats 1300000 in
theorem poissonNear_linearStatistic (hOne : PoissonNearOnePoint)
    (hRate : GrowingWidthBulkDensityRate bulkMeanDensityLimit)
    {δ c : ℝ} (hδ : 0<δ) (hδ' : δ<1) (hc : 0<c)
    (hLower : ∀ W : ℕ,0<W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z)
    (W L : ℕ→ℕ) (z : ℕ→ℂ) (hZ : ∀ n,z n∈bulk δ)
    (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hGrow : Tendsto W atTop atTop)
    (hb : Tendsto (fun n ↦ poissonAspectRoot (W n) (L n)) atTop atTop)
    (hNear : ∀ n,poissonAspectRoot (W n) (L n)^3≤(W n:ℝ))
    (hS_top : Tendsto (fun n ↦ Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))) atTop atTop)
    {f : ℂ → ℝ} (hf : Continuous f) (hCpt : HasCompactSupport f)
    (hf₀ : ∀ w, 0≤f w) (hf₁ : ∀ w, f w≤1) :
    let s (n : ℕ) := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
    Tendsto (fun n ↦ ∫ A : BandMatrix (W n) (L n),
      ∑ j, f ((s n:ℂ)*(orderedEigenvalues A j-z n)) ∂matrixLaw (W n) (L n))
      atTop (𝓝 (∫ u : ℂ, f u)) := by
  intro s
  let ν (n : ℕ) := bulkMeanDensityLimit (W n) (z n)
  let I : ℝ := ∫ u : ℂ, f u
  have hI : 0≤I := integral_nonneg hf₀
  have hν (n : ℕ) : c≤ν n := hLower (W n) (Nat.succ_le_iff.mp (hW n)) (z n) (hZ n)
  obtain ⟨R,hR,hSupport⟩ := hCpt.isBounded.subset_ball_lt 0 (0:ℂ)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let γ := ε*c/(2*(1+I))
  have hγ : 0<γ := by unfold γ; positivity
  have hRing := hOne (δ/2) (by positivity) (by linarith) W L hW hL hGrow hb hNear
  have hInfinite := tendsto_bulkDensity_of_growingWidthRate hRate hδ hδ' hGrow hZ
  have hHalf : 0<γ/2 := half_pos hγ
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hRing _ hHalf,
    Metric.tendsto_nhds.mp hInfinite _ hHalf,hS_top.eventually_ge_atTop (8*R/δ)] with n hn hd hsBig
  have hWn : 0<W n := Nat.succ_le_iff.mp (hW n)
  have hLn : 0<L n := (by decide : 0<4).trans_le (hL n)
  have hNn : (0:ℝ)<((W n*L n:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos hWn hLn
  have hs : 0<s n := Real.sqrt_pos_of_pos (mul_pos hNn (hc.trans_le (hν n)))
  have hsN : s n^2=(((W n*L n:ℕ):ℝ))*ν n :=
    Real.sq_sqrt (mul_nonneg hNn.le (hc.le.trans (hν n)))
  have hTest (u : ℂ) (hu : f u≠0) :
      |(finiteRingDensity (W n) (L n) (z n+u/(s n:ℂ))).toReal-ν n|≤γ :=
    by
      have hGeo : (‖(0:ℂ)‖+R)/s n≤δ/8 := by
        simp only [norm_zero,zero_add]
        apply (div_le_iff₀ hs).mpr
        linarith [(div_le_iff₀ hδ).mp hsBig]
      have hBulk := unfolded_closedBall_subset_bulk hδ hδ'.le hs (hZ n) hGeo
      have hu' : z n+u/(s n:ℂ)∈bulk (δ/2) := by
        apply hBulk
        have huR := ball_subset_closedBall (hSupport (subset_tsupport _ (Function.mem_support.mpr hu)))
        simp only [mem_closedBall,dist_zero_right] at huR
        simpa only [zero_div,add_zero,mem_closedBall,dist_self_add_left,dist_self_add_right,
          dist_eq_norm,add_sub_cancel_left,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
          using div_le_div_of_nonneg_right huR hs.le
      rw [← Real.dist_eq]
      exact (dist_triangle_right _ _ Real.pi⁻¹).trans (by
        have h₁ := hn _ hu'
        rw [dist_comm] at h₁
        change dist (ν n) Real.pi⁻¹<γ/2 at hd
        linarith)
  have hError := abs_integral_unfoldedRingTest_sub_le_of_density hWn hLn hs
    (hc.trans_le (hν n)) hγ.le hsN (z n) hf hCpt hf₀ hf₁ hTest
  have hBound : γ/ν n*I≤ε/2 := by
    calc
      _ ≤ γ/c*I :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hγ.le hc (hν n)) hI
      _ = (ε/2)*(I/(1+I)) := by unfold γ; field_simp
      _ ≤ ε/2 := by
        have hFrac : I/(1+I)≤1 := div_le_one_of_le₀ (by linarith) (by positivity)
        exact (mul_le_mul_of_nonneg_left hFrac (by positivity : 0≤ε/2)).trans_eq (mul_one _)
  rw [Real.dist_eq]
  exact (hError.trans hBound).trans_lt (by linarith)

end NHBandPoisson
