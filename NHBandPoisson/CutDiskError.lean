module

public import NHBandPoisson.OpenCutDiskComparison
public import NHBandPoisson.RingCutDiskComparison

/-! Expected collar counts depend only on the widths and lengths of
the collar components. A common error bound serves all cuts in a ring. -/

@[expose] public section

open MeasureTheory Metric
open scoped Matrix ENNReal

namespace NHBandPoisson

variable {W L M m h : ℕ}

noncomputable def expectedOpenCount (W ℓ : ℕ) (S : Set ℂ) : ℝ≥0∞ :=
  ∫⁻ A : BandMatrix W ℓ, ENNReal.ofReal (eigenvalueCountIn A S:ℝ) ∂openMatrixLaw W ℓ

noncomputable def cutCollarExpectedCount (W h : ℕ) (S : Set ℂ) : ℝ≥0∞ :=
  expectedOpenCount W (2*h+2*h) S+
    (expectedOpenCount W (2*h) S+expectedOpenCount W (2*h) S)

noncomputable def expectedOpenDiskCount (W ℓ : ℕ) (z : ℂ) (R : ℝ) : ℝ≥0∞ :=
  ∫⁻ A : BandMatrix W ℓ, ENNReal.ofReal (eigenvalueCountIn A (ball z R):ℝ) ∂openMatrixLaw W ℓ

noncomputable def cutCollarExpectedDiskCount (W h : ℕ) (z : ℂ) (R : ℝ) : ℝ≥0∞ :=
  expectedOpenDiskCount W (2*h+2*h) z R+
    (expectedOpenDiskCount W (2*h) z R+expectedOpenDiskCount W (2*h) z R)

noncomputable def cutDiskTraceError (W ℓ h : ℕ) (R C c : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (R*((ℓ*W+(2*h+2*h)*W:ℕ):ℝ)*
    (2880*(max 1 C)^2*(W:ℝ)^39*Real.exp (-(c/9)*(↑(h-1):ℝ)/W)))

noncomputable def cutCountError (W ℓ h : ℕ) (S : Set ℂ) (R C c : ℝ) : ℝ≥0∞ :=
  cutDiskTraceError W ℓ h R C c+cutCollarExpectedCount W h S

noncomputable def cutDiskError (W ℓ h : ℕ) (z : ℂ) (R C c : ℝ) : ℝ≥0∞ :=
  cutDiskTraceError W ℓ h R C c+cutCollarExpectedDiskCount W h z R

theorem cutCountError_mono_length {ℓ ℓ' : ℕ} (hℓ : ℓ≤ℓ') (S : Set ℂ) {R : ℝ}
    (hR : 0≤R) (C c : ℝ) : cutCountError W ℓ h S R C c≤cutCountError W ℓ' h S R C c := by
  unfold cutCountError cutDiskTraceError
  apply add_le_add _ le_rfl
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_right W hℓ) _) hR)
    (by positivity)

theorem cutDiskError_mono_length {ℓ ℓ' : ℕ} (hℓ : ℓ≤ℓ') (z : ℂ) {R : ℝ}
    (hR : 0≤R) (C c : ℝ) : cutDiskError W ℓ h z R C c≤cutDiskError W ℓ' h z R C c :=
  cutCountError_mono_length hℓ (ball z R) hR C c

private theorem lintegral_ofReal_count_comp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : ℕ} {F : Ω → BandMatrix W n} (hF : MeasurePreserving F μ (openMatrixLaw W n))
    {S : Set ℂ} (hS : MeasurableSet S) :
    (∫⁻ A, ENNReal.ofReal (eigenvalueCountIn (F A) S:ℝ) ∂μ)=expectedOpenCount W n S :=
  hF.lintegral_comp (ENNReal.measurable_ofReal.comp (measurable_eigenvalueCountIn_real hS))

private theorem lintegral_ofReal_count_add_comp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n n' : ℕ} {F : Ω → BandMatrix W n} {G : Ω → BandMatrix W n'}
    (hF : MeasurePreserving F μ (openMatrixLaw W n)) (hG : MeasurePreserving G μ (openMatrixLaw W n'))
    {S : Set ℂ} (hS : MeasurableSet S) :
    (∫⁻ A, ENNReal.ofReal ((eigenvalueCountIn (F A) S:ℝ)+(eigenvalueCountIn (G A) S:ℝ)) ∂μ)=
      expectedOpenCount W n S+expectedOpenCount W n' S := by
  simp_rw [ENNReal.ofReal_add (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  have h : Measurable (fun A ↦ ENNReal.ofReal (eigenvalueCountIn (F A) S:ℝ)) :=
    (ENNReal.measurable_ofReal.comp (measurable_eigenvalueCountIn_real hS)).comp hF.measurable
  rw [lintegral_add_left h,lintegral_ofReal_count_comp hF hS,lintegral_ofReal_count_comp hG hS]

theorem lintegral_openCut_count_sub_le_cutCountError
    (hW : 0<W) (hh : 0<h) (hL : 2*h≤L) (hM : 2*h≤M) (U : SpectralCountRegion)
    {q C c : ℝ} (hq : 0<q) (hq' : q≤3/8) (hC : 0<C) (hc : 0≤c)
    {K : Set ℂ} (hBoundary : U.boundary⊆K) (hDecay : GaussianBoxBlockDecay W K q C c) :
    let S := U.interior
    let eL := pathSplitLeftEmbedding W L M
    let eR := pathSplitRightEmbedding W L M
    (∫⁻ A, ENNReal.ofReal
      |(eigenvalueCountIn A S:ℝ)-
        ((eigenvalueCountIn (A.submatrix eL eL) S:ℝ)+(eigenvalueCountIn (A.submatrix eR eR) S:ℝ))|
        ∂openMatrixLaw W (L+M))≤cutCountError W (L+M) h U.interior U.factor C c := by
  let μ := openMatrixLaw W (L+M)
  let X (A : BandMatrix W (L+M)) := openCutAugmentedTarget hL hM A 2
  let Y (A : BandMatrix W (L+M)) := openCutAugmentedSource hL hM A 1
  let Z (A : BandMatrix W (L+M)) := openCutAugmentedSource hL hM A 2
  have hX : MeasurePreserving X μ (openMatrixLaw W (2*h+2*h)) :=
    measurePreserving_openCutAugmentedTarget hL hM 2
  have hY : MeasurePreserving Y μ (openMatrixLaw W (2*h)) :=
    measurePreserving_openCutAugmentedSource hL hM 1
  have hZ : MeasurePreserving Z μ (openMatrixLaw W (2*h)) :=
    measurePreserving_openCutAugmentedSource hL hM 2
  have hCount := lintegral_openCut_count_sub_le hW hh hL hM U hq hq' hC hc hBoundary hDecay
  dsimp only at hCount ⊢
  refine hCount.trans ?_
  let n := ((L+M)*W+(2*h+2*h)*W:ℕ)
  change ENNReal.ofReal (U.factor*(n:ℝ)*(1440*(max 1 C)^2*(W:ℝ)^39*Real.exp (-(c/9)*h/W)))+
    (∫⁻ A, ENNReal.ofReal (eigenvalueCountIn (X A) U.interior:ℝ) ∂μ)+
    (∫⁻ A, ENNReal.ofReal ((eigenvalueCountIn (Y A) U.interior:ℝ)+
      (eigenvalueCountIn (Z A) U.interior:ℝ)) ∂μ)≤cutCountError W (L+M) _ U.interior U.factor C c
  rw [lintegral_ofReal_count_comp hX U.measurable_interior,lintegral_ofReal_count_add_comp hY hZ U.measurable_interior,
    add_assoc,cutCountError,cutCollarExpectedCount,cutDiskTraceError]
  apply add_le_add _ le_rfl
  apply ENNReal.ofReal_le_ofReal
  have he : Real.exp (-(c/9)*(h:ℝ)/W)≤Real.exp (-(c/9)*(↑(h-1):ℝ)/W) := by
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonpos_left (by exact_mod_cast Nat.sub_le h 1) (by linarith)) (by positivity)
  have hcoeff : (1440:ℝ)*(max 1 C)^2*(W:ℝ)^39≤2880*(max 1 C)^2*(W:ℝ)^39 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
  have hFactor := U.factor_nonneg
  exact mul_le_mul_of_nonneg_left (mul_le_mul hcoeff he (by positivity) (by positivity)) (by positivity)

theorem lintegral_openCut_diskCount_sub_le_cutDiskError
    (hW : 0<W) (hh : 0<h) (hL : 2*h≤L) (hM : 2*h≤M) (z : ℂ) {R : ℝ} (hR : 0≤R)
    {q C c : ℝ} (hq : 0<q) (hq' : q≤3/8) (hC : 0<C) (hc : 0≤c)
    {K : Set ℂ} (hSphere : sphere z R⊆K) (hDecay : GaussianBoxBlockDecay W K q C c) :
    let S := ball z R
    let eL := pathSplitLeftEmbedding W L M
    let eR := pathSplitRightEmbedding W L M
    (∫⁻ A, ENNReal.ofReal
      |(eigenvalueCountIn A S:ℝ)-
        ((eigenvalueCountIn (A.submatrix eL eL) S:ℝ)+(eigenvalueCountIn (A.submatrix eR eR) S:ℝ))|
        ∂openMatrixLaw W (L+M))≤cutDiskError W (L+M) h z R C c :=
  lintegral_openCut_count_sub_le_cutCountError hW hh hL hM (SpectralCountRegion.disk z R hR)
    hq hq' hC hc hSphere hDecay

theorem lintegral_ringCut_count_sub_le_cutCountError
    (hW : 0<W) (hh : 0<h) (hr : 2*h+2*h<m+3) (U : SpectralCountRegion)
    {q C c : ℝ} (hq : 0<q) (hq' : q≤3/8) (hC : 0<C) (hc : 0≤c)
    {K : Set ℂ} (hBoundary : U.boundary⊆K) (hDecay : GaussianBoxBlockDecay W K q C c) :
    (∫⁻ A, ENNReal.ofReal
      |(eigenvalueCountIn A U.interior:ℝ)-(eigenvalueCountIn (cutPeriodicWrap A) U.interior:ℝ)| ∂matrixLaw W (m+3))≤
      cutCountError W (m+3) h U.interior U.factor C c := by
  let ℓ := m+3
  let μ := matrixLaw W ℓ
  let X (A : BandMatrix W ℓ) := ringCutAugmentedTarget hr hh A 1
  let Y (A : BandMatrix W ℓ) := ringCutAugmentedSource hr A 1
  let Z (A : BandMatrix W ℓ) := ringCutAugmentedSource hr A 2
  have hX : MeasurePreserving X μ (openMatrixLaw W (2*h+2*h)) :=
    measurePreserving_ringCutAugmentedTarget hr hh 1
  have hY : MeasurePreserving Y μ (openMatrixLaw W (2*h)) :=
    (measurePreserving_openIntervalRestriction W (ℓ-2*h) (by omega : ℓ-2*h+2*h≤ℓ)).comp
      (measurePreserving_cutPeriodicWrap W ℓ)
  have hZ : MeasurePreserving Z μ (openMatrixLaw W (2*h)) :=
    (measurePreserving_openIntervalRestriction W 0 (by omega : 0+2*h≤ℓ)).comp
      (measurePreserving_cutPeriodicWrap W ℓ)
  have hCount := lintegral_ringCut_count_sub_le hW hh hr U hq hq' hC hc hBoundary hDecay
  dsimp only at hCount
  refine hCount.trans ?_
  change cutDiskTraceError W ℓ _ U.factor C c+
    (∫⁻ A, ENNReal.ofReal (eigenvalueCountIn (X A) U.interior:ℝ) ∂μ)+
    (∫⁻ A, ENNReal.ofReal ((eigenvalueCountIn (Y A) U.interior:ℝ)+
      (eigenvalueCountIn (Z A) U.interior:ℝ)) ∂μ)≤cutCountError W ℓ _ U.interior U.factor C c
  rw [lintegral_ofReal_count_comp hX U.measurable_interior,lintegral_ofReal_count_add_comp hY hZ U.measurable_interior,
    add_assoc,cutCountError,cutCollarExpectedCount]
  exact le_rfl

theorem lintegral_ringCut_diskCount_sub_le_cutDiskError
    (hW : 0<W) (hh : 0<h) (hr : 2*h+2*h<m+3) (z : ℂ) {R : ℝ} (hR : 0≤R)
    {q C c : ℝ} (hq : 0<q) (hq' : q≤3/8) (hC : 0<C) (hc : 0≤c)
    {K : Set ℂ} (hSphere : sphere z R⊆K) (hDecay : GaussianBoxBlockDecay W K q C c) :
    (∫⁻ A, ENNReal.ofReal
      |(eigenvalueCountIn A (ball z R):ℝ)-(eigenvalueCountIn (cutPeriodicWrap A) (ball z R):ℝ)| ∂matrixLaw W (m+3))≤
      cutDiskError W (m+3) h z R C c :=
  lintegral_ringCut_count_sub_le_cutCountError hW hh hr (SpectralCountRegion.disk z R hR)
    hq hq' hC hc hSphere hDecay

end NHBandPoisson
