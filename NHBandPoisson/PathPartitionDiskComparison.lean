module

public import NHBandPoisson.CutDiskError

/-! A partition is an ordered list of consecutive paths. The count
comparison telescopes over the cuts, with a common collar error. -/

@[expose] public section

open MeasureTheory Metric
open scoped Matrix ENNReal

namespace NHBandPoisson

inductive OpenPathPartition : ℕ → Type
  | single (ℓ : ℕ) : OpenPathPartition ℓ
  | split (L : ℕ) {M : ℕ} (tail : OpenPathPartition M) : OpenPathPartition (L+M)

namespace OpenPathPartition

variable {W ℓ : ℕ}

def cutCount : {ℓ : ℕ} → OpenPathPartition ℓ → ℕ
  | _, .single _ => 0
  | _, .split _ tail => tail.cutCount+1

def minimumLength (k : ℕ) : {ℓ : ℕ} → OpenPathPartition ℓ → Prop
  | _, .single ℓ => k≤ℓ
  | _, .split L tail => k≤L ∧ tail.minimumLength k

theorem le_length_of_minimumLength {k : ℕ} (P : OpenPathPartition ℓ) (hP : P.minimumLength k) :
    k≤ℓ := by
  cases P with
  | single => exact hP
  | split L P =>
    have h₁ : k≤L := hP.1
    omega

noncomputable def eigenvalueCount (S : Set ℂ) : {ℓ : ℕ} → OpenPathPartition ℓ → BandMatrix W ℓ → ℕ
  | _, .single _, A => eigenvalueCountIn A S
  | _, @OpenPathPartition.split L M tail, A =>
      let eL := pathSplitLeftEmbedding W L M
      let eR := pathSplitRightEmbedding W L M
      eigenvalueCountIn (A.submatrix eL eL) S+tail.eigenvalueCount S (A.submatrix eR eR)

theorem measurable_eigenvalueCount_real (S : Set ℂ) (hS : MeasurableSet S) (P : OpenPathPartition ℓ) :
    Measurable (fun A : BandMatrix W ℓ ↦ (P.eigenvalueCount S A:ℝ)) := by
  induction P with
  | single => exact measurable_eigenvalueCountIn_real hS
  | @split L M P ih =>
    let eL := pathSplitLeftEmbedding W L M
    let eR := pathSplitRightEmbedding W L M
    simp only [eigenvalueCount,Nat.cast_add]
    exact ((measurable_eigenvalueCountIn_real hS).comp (continuous_id.matrix_submatrix eL eL).measurable).add
      (ih.comp (continuous_id.matrix_submatrix eR eR).measurable)

end OpenPathPartition

theorem lintegral_ofReal_abs_sub_triangle {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A B C : Ω → ℝ) (hA : Measurable A) (hB : Measurable B) :
    (∫⁻ ω, ENNReal.ofReal |A ω-C ω| ∂μ)≤
      (∫⁻ ω, ENNReal.ofReal |A ω-B ω| ∂μ)+(∫⁻ ω, ENNReal.ofReal |B ω-C ω| ∂μ) := by
  have h : Measurable (fun ω ↦ ENNReal.ofReal |A ω-B ω|) :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (hA.sub hB))
  rw [← lintegral_add_left h]
  apply lintegral_mono
  intro ω
  change ENNReal.ofReal |A ω-C ω|≤ENNReal.ofReal |A ω-B ω|+ENNReal.ofReal |B ω-C ω|
  rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)

set_option maxHeartbeats 800000 in
theorem lintegral_openPartition_count_sub_le
    {W ℓ h : ℕ} (P : OpenPathPartition ℓ) (hP : P.minimumLength (2*h))
    (hW : 0<W) (hh : 0<h) (U : SpectralCountRegion)
    {q C c : ℝ} (hq : 0<q) (hq' : q≤3/8) (hC : 0<C) (hc : 0≤c)
    {K : Set ℂ} (hBoundary : U.boundary⊆K) (hDecay : GaussianBoxBlockDecay W K q C c) :
    (∫⁻ A : BandMatrix W ℓ, ENNReal.ofReal
      |(eigenvalueCountIn A U.interior:ℝ)-(P.eigenvalueCount U.interior A:ℝ)| ∂openMatrixLaw W ℓ)≤
      (P.cutCount:ℝ≥0∞)*cutCountError W ℓ h U.interior U.factor C c := by
  induction P with
  | single L => simp [OpenPathPartition.eigenvalueCount,OpenPathPartition.cutCount]
  | @split L M P ih =>
    let Ω := BandMatrix W (L+M)
    let μ := openMatrixLaw W (L+M)
    let S := U.interior
    let eL := pathSplitLeftEmbedding W L M
    let eR := pathSplitRightEmbedding W L M
    let XL (A : Ω) := A.submatrix eL eL
    let XR (A : Ω) := A.submatrix eR eR
    let a (A : Ω) : ℝ := eigenvalueCountIn A S
    let b (A : Ω) : ℝ := (eigenvalueCountIn (XL A) S:ℝ)+(eigenvalueCountIn (XR A) S:ℝ)
    let d (A : Ω) : ℝ := (eigenvalueCountIn (XL A) S:ℝ)+(P.eigenvalueCount S (XR A):ℝ)
    let G (A : BandMatrix W M) := ENNReal.ofReal |(eigenvalueCountIn A S:ℝ)-(P.eigenvalueCount S A:ℝ)|
    let E := cutCountError W (L+M) h U.interior U.factor C c
    have hL : 2*h≤L := hP.1
    have hM : 2*h≤M := P.le_length_of_minimumLength hP.2
    have hXL : MeasurePreserving XL μ (openMatrixLaw W L) :=
      measurePreserving_openIntervalRestriction W 0 (by omega : 0+L≤L+M)
    have hXR : MeasurePreserving XR μ (openMatrixLaw W M) :=
      measurePreserving_openIntervalRestriction W L (le_refl _)
    have ha : Measurable a := measurable_eigenvalueCountIn_real U.measurable_interior
    have hb : Measurable b := ((measurable_eigenvalueCountIn_real U.measurable_interior).comp hXL.measurable).add
      ((measurable_eigenvalueCountIn_real U.measurable_interior).comp hXR.measurable)
    have hG : Measurable G := ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
      ((measurable_eigenvalueCountIn_real U.measurable_interior).sub
        (P.measurable_eigenvalueCount_real S U.measurable_interior)))
    have hEq (A : Ω) : (b A-d A)=(eigenvalueCountIn (XR A) S:ℝ)-(P.eigenvalueCount S (XR A):ℝ) := by
      unfold b d
      ring
    simp only [OpenPathPartition.eigenvalueCount,OpenPathPartition.cutCount,Nat.cast_add,Nat.cast_one]
    change (∫⁻ A, ENNReal.ofReal |a A-d A| ∂μ)≤((P.cutCount:ℝ≥0∞)+1)*E
    calc
      _ ≤ (∫⁻ A, ENNReal.ofReal |a A-b A| ∂μ)+(∫⁻ A, ENNReal.ofReal |b A-d A| ∂μ) :=
        lintegral_ofReal_abs_sub_triangle μ a b d ha hb
      _ ≤ E+(P.cutCount:ℝ≥0∞)*E := by
        apply add_le_add
        · exact lintegral_openCut_count_sub_le_cutCountError hW hh hL hM U hq hq' hC hc hBoundary hDecay
        · simp_rw [hEq]
          change (∫⁻ A, G (XR A) ∂μ)≤_
          rw [hXR.lintegral_comp hG]
          exact (ih hP.2).trans (mul_le_mul' le_rfl (cutCountError_mono_length (W := W) (h := h)
            (by omega : M≤L+M) U.interior U.factor_nonneg C c))
      _ = _ := by rw [add_mul,one_mul,add_comm]

theorem lintegral_openPartition_diskCount_sub_le
    {W ℓ h : ℕ} (P : OpenPathPartition ℓ) (hP : P.minimumLength (2*h))
    (hW : 0<W) (hh : 0<h) (z : ℂ) {R : ℝ} (hR : 0≤R)
    {q C c : ℝ} (hq : 0<q) (hq' : q≤3/8) (hC : 0<C) (hc : 0≤c)
    {K : Set ℂ} (hSphere : sphere z R⊆K) (hDecay : GaussianBoxBlockDecay W K q C c) :
    (∫⁻ A : BandMatrix W ℓ, ENNReal.ofReal
      |(eigenvalueCountIn A (ball z R):ℝ)-(P.eigenvalueCount (ball z R) A:ℝ)| ∂openMatrixLaw W ℓ)≤
      (P.cutCount:ℝ≥0∞)*cutDiskError W ℓ h z R C c :=
  lintegral_openPartition_count_sub_le P hP hW hh (SpectralCountRegion.disk z R hR)
    hq hq' hC hc hSphere hDecay

theorem lintegral_ringPartition_count_sub_le
    {W m h : ℕ} (P : OpenPathPartition (m+3)) (hP : P.minimumLength (2*h))
    (hW : 0<W) (hh : 0<h) (hr : 2*h+2*h<m+3) (U : SpectralCountRegion)
    {q C c : ℝ} (hq : 0<q) (hq' : q≤3/8) (hC : 0<C) (hc : 0≤c)
    {K : Set ℂ} (hBoundary : U.boundary⊆K) (hDecay : GaussianBoxBlockDecay W K q C c) :
    (∫⁻ A : BandMatrix W (m+3), ENNReal.ofReal
      |(eigenvalueCountIn A U.interior:ℝ)-(P.eigenvalueCount U.interior (cutPeriodicWrap A):ℝ)| ∂matrixLaw W (m+3))≤
      ((P.cutCount+1:ℕ):ℝ≥0∞)*cutCountError W (m+3) h U.interior U.factor C c := by
  let ℓ := m+3
  let Ω := BandMatrix W ℓ
  let S := U.interior
  let μ := matrixLaw W ℓ
  let Y : Ω → Ω := cutPeriodicWrap
  let a (A : Ω) : ℝ := eigenvalueCountIn A S
  let b (A : Ω) : ℝ := eigenvalueCountIn (Y A) S
  let d (A : Ω) : ℝ := P.eigenvalueCount S (Y A)
  let G (A : Ω) := ENNReal.ofReal |(eigenvalueCountIn A S:ℝ)-(P.eigenvalueCount S A:ℝ)|
  let E := cutCountError W ℓ h U.interior U.factor C c
  have hY : MeasurePreserving Y μ (openMatrixLaw W ℓ) := measurePreserving_cutPeriodicWrap W ℓ
  have ha : Measurable a := measurable_eigenvalueCountIn_real U.measurable_interior
  have hb : Measurable b := (measurable_eigenvalueCountIn_real U.measurable_interior).comp hY.measurable
  have hG : Measurable G := ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
    ((measurable_eigenvalueCountIn_real U.measurable_interior).sub
      (P.measurable_eigenvalueCount_real S U.measurable_interior)))
  change (∫⁻ A, ENNReal.ofReal |a A-d A| ∂μ)≤((P.cutCount+1:ℕ):ℝ≥0∞)*E
  calc
    _ ≤ (∫⁻ A, ENNReal.ofReal |a A-b A| ∂μ)+(∫⁻ A, ENNReal.ofReal |b A-d A| ∂μ) :=
      lintegral_ofReal_abs_sub_triangle μ a b d ha hb
    _ ≤ E+(P.cutCount:ℝ≥0∞)*E := by
      apply add_le_add
      · exact lintegral_ringCut_count_sub_le_cutCountError hW hh hr U hq hq' hC hc hBoundary hDecay
      · change (∫⁻ A, G (Y A) ∂μ)≤_
        rw [hY.lintegral_comp hG]
        exact lintegral_openPartition_count_sub_le P hP hW hh U hq hq' hC hc hBoundary hDecay
    _ = _ := by rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]

theorem lintegral_ringPartition_diskCount_sub_le
    {W m h : ℕ} (P : OpenPathPartition (m+3)) (hP : P.minimumLength (2*h))
    (hW : 0<W) (hh : 0<h) (hr : 2*h+2*h<m+3) (z : ℂ) {R : ℝ} (hR : 0≤R)
    {q C c : ℝ} (hq : 0<q) (hq' : q≤3/8) (hC : 0<C) (hc : 0≤c)
    {K : Set ℂ} (hSphere : sphere z R⊆K) (hDecay : GaussianBoxBlockDecay W K q C c) :
    (∫⁻ A : BandMatrix W (m+3), ENNReal.ofReal
      |(eigenvalueCountIn A (ball z R):ℝ)-(P.eigenvalueCount (ball z R) (cutPeriodicWrap A):ℝ)| ∂matrixLaw W (m+3))≤
      ((P.cutCount+1:ℕ):ℝ≥0∞)*cutDiskError W (m+3) h z R C c :=
  lintegral_ringPartition_count_sub_le P hP hW hh hr (SpectralCountRegion.disk z R hR)
    hq hq' hC hc hSphere hDecay

end NHBandPoisson
