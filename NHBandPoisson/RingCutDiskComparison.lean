module

public import NHBandPoisson.RingCutBoxFamilies
public import NHBandPoisson.AugmentedCountTransfer

/-! An expected disk count bound for opening the periodic seam. -/

@[expose] public section

open MeasureTheory Metric
open scoped Matrix ENNReal BigOperators

namespace NHBandPoisson

variable {W m h : ℕ}

private theorem sum_fin_two {E : Type*} [AddCommMonoid E] (f : Fin 2 → E) :
    (∑ i, f i)=f 0+f 1 := by
  simp [Fin.sum_univ_succ]

private theorem sum_fin_three {E : Type*} [AddCommMonoid E] (f : Fin 3 → E) :
    (∑ i, f i)=f 0+f 1+f 2 := by
  simp [Fin.sum_univ_succ,add_assoc]

set_option maxHeartbeats 1100000 in
theorem lintegral_ringCut_count_sub_le
    (hW : 0<W) (hh : 0<h) (hr : 2*h+2*h<m+3) (U : SpectralCountRegion)
    {q C c : ℝ} (hq : 0<q) (hq' : q≤3/8) (hC : 0<C) (hc : 0≤c)
    {K : Set ℂ} (hBoundary : U.boundary⊆K) (hDecay : GaussianBoxBlockDecay W K q C c) :
    let μ := matrixLaw W (m+3)
    let S := U.interior
    let e := ringCutCollarEmbedding W hr hh
    let fL := ringCutSuffixEmbedding W hr
    let fR := ringCutPrefixEmbedding W hr
    (∫⁻ A, ENNReal.ofReal |(eigenvalueCountIn A S:ℝ)-(eigenvalueCountIn (cutPeriodicWrap A) S:ℝ)| ∂μ)≤
      ENNReal.ofReal (U.factor*(((m+3)*W+(2*h+2*h)*W:ℕ):ℝ)*
        (2880*(max 1 C)^2*(W:ℝ)^39*Real.exp (-(c/9)*(↑(h-1):ℝ)/W)))+
      (∫⁻ A, ENNReal.ofReal (eigenvalueCountIn (A.submatrix e e) S:ℝ) ∂μ)+
      (∫⁻ A, ENNReal.ofReal
        ((eigenvalueCountIn ((cutPeriodicWrap A).submatrix fL fL) S:ℝ)+
          (eigenvalueCountIn ((cutPeriodicWrap A).submatrix fR fR) S:ℝ)) ∂μ) := by
  let ℓ := m+3
  let Ω := BandMatrix W ℓ
  let μ := matrixLaw W ℓ
  let S := U.interior
  let e := ringCutCollarEmbedding W hr hh
  let fL := ringCutSuffixEmbedding W hr
  let fR := ringCutPrefixEmbedding W hr
  let E := 2880*(max 1 C)^2*(W:ℝ)^39*Real.exp (-(c/9)*(↑(h-1):ℝ)/W)
  let n := (ℓ*W+(2*h+2*h)*W:ℕ)
  let a (A : Ω) : ℝ := eigenvalueCountIn A S
  let b (A : Ω) : ℝ := eigenvalueCountIn (cutPeriodicWrap A) S
  let d (A : Ω) : ℝ := (eigenvalueCountIn ((cutPeriodicWrap A).submatrix fL fL) S:ℝ)+
    (eigenvalueCountIn ((cutPeriodicWrap A).submatrix fR fR) S:ℝ)
  let k (A : Ω) : ℝ := eigenvalueCountIn (A.submatrix e e) S
  let source (i : Fin 3) (A : Ω) := ringCutAugmentedSource hr A i
  let target (i : Fin 2) (A : Ω) := ringCutAugmentedTarget hr hh A i
  have hS (i : Fin 3) : Measurable (source i) := measurable_ringCutAugmentedSource hr i
  have hT (i : Fin 2) : Measurable (target i) := (measurePreserving_ringCutAugmentedTarget hr hh i).measurable
  have hs (A : Ω) : (boxFamilyEigenvalueCount (ringCutAugmentedSourceSizes ℓ h) (fun i ↦ source i A) S:ℝ)=a A+d A := by
    unfold boxFamilyEigenvalueCount
    rw [sum_fin_three,Nat.cast_add,Nat.cast_add]
    change a A+(eigenvalueCountIn ((cutPeriodicWrap A).submatrix fL fL) S:ℝ)+
      (eigenvalueCountIn ((cutPeriodicWrap A).submatrix fR fR) S:ℝ)=_
    unfold d
    ring
  have ht (A : Ω) : (boxFamilyEigenvalueCount (ringCutAugmentedTargetSizes ℓ h) (fun i ↦ target i A) S:ℝ)=b A+k A := by
    unfold boxFamilyEigenvalueCount
    rw [sum_fin_two,Nat.cast_add]
    rfl
  have hTrace w (hw : w∈U.boundary) :
      (∫⁻ A, ENNReal.ofReal ‖boxFamilyResolventTrace (ringCutAugmentedSourceSizes ℓ h) (fun i ↦ source i A) w-
        boxFamilyResolventTrace (ringCutAugmentedTargetSizes ℓ h) (fun i ↦ target i A) w‖ ∂μ)≤
        ENNReal.ofReal ((n:ℝ)*E) := by
    have hAugmentedTrace := lintegral_ringCut_augmentedTraceDifference_le hW hh hr w hq hq' hC hc (hBoundary hw) hDecay
    have hA (A : Ω) :
        boxFamilyResolventTrace (ringCutAugmentedSourceSizes ℓ h) (fun i ↦ source i A) w-
          boxFamilyResolventTrace (ringCutAugmentedTargetSizes ℓ h) (fun i ↦ target i A) w=
        (shiftedBandMatrix A w)⁻¹.trace-(shiftedBandMatrix (cutPeriodicWrap A) w)⁻¹.trace+
          ((shiftedBandMatrix ((cutPeriodicWrap A).submatrix fL fL) w)⁻¹.trace+
            (shiftedBandMatrix ((cutPeriodicWrap A).submatrix fR fR) w)⁻¹.trace)-
          (shiftedBandMatrix (A.submatrix e e) w)⁻¹.trace := by
      unfold boxFamilyResolventTrace
      rw [sum_fin_three,sum_fin_two]
      change (shiftedBandMatrix A w)⁻¹.trace+
        (shiftedBandMatrix ((cutPeriodicWrap A).submatrix fL fL) w)⁻¹.trace+
        (shiftedBandMatrix ((cutPeriodicWrap A).submatrix fR fR) w)⁻¹.trace-
        ((shiftedBandMatrix (cutPeriodicWrap A) w)⁻¹.trace+
          (shiftedBandMatrix (A.submatrix e e) w)⁻¹.trace)=_
      ring
    simp_rw [hA]
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg n),ENNReal.ofReal_natCast]
    exact hAugmentedTrace
  have hE : 0≤E := by unfold E; positivity
  have hAugmentedCount := U.trace_bound μ (ringCutAugmentedSourceSizes ℓ h)
    (ringCutAugmentedTargetSizes ℓ h) source target hS hT (by positivity : 0≤(n:ℝ)*E)
    (ae_ringCutAugmentedSource_eigenvalues_avoid_set hW hr hh U.measurable_boundary U.volume_boundary)
    (ae_ringCutAugmentedTarget_eigenvalues_avoid_set hW hr hh U.measurable_boundary U.volume_boundary) hTrace
  change
    (∫⁻ A : Ω, ENNReal.ofReal
      |(boxFamilyEigenvalueCount (ringCutAugmentedSourceSizes ℓ h) (fun i ↦ source i A) S:ℝ)-
        (boxFamilyEigenvalueCount (ringCutAugmentedTargetSizes ℓ h) (fun i ↦ target i A) S:ℝ)| ∂μ)≤
      ENNReal.ofReal (U.factor*((n:ℝ)*E)) at hAugmentedCount
  simp_rw [hs,ht] at hAugmentedCount
  have ha : Measurable a := measurable_eigenvalueCountIn_real U.measurable_interior
  have hb : Measurable b := (measurable_eigenvalueCountIn_real U.measurable_interior).comp (continuous_cutPeriodicWrap W ℓ).measurable
  have hk : Measurable k := (measurable_eigenvalueCountIn_real U.measurable_interior).comp (continuous_id.matrix_submatrix e e).measurable
  have hd : Measurable d := (((measurable_eigenvalueCountIn_real U.measurable_interior).comp
    ((continuous_id.matrix_submatrix fL fL).comp (continuous_cutPeriodicWrap W ℓ)).measurable).add
      ((measurable_eigenvalueCountIn_real U.measurable_interior).comp
        ((continuous_id.matrix_submatrix fR fR).comp (continuous_cutPeriodicWrap W ℓ)).measurable))
  have h' := lintegral_abs_count_sub_le_augmented μ a b k d ha hb hk hd (fun _ ↦ by unfold k; positivity)
    (fun _ ↦ by unfold d; positivity) _ hAugmentedCount
  simpa only [a,b,k,d,E,n,ℓ,μ,S,mul_assoc] using h'


theorem lintegral_ringCut_diskCount_sub_le
    (hW : 0<W) (hh : 0<h) (hr : 2*h+2*h<m+3) (z : ℂ) {R : ℝ} (hR : 0≤R)
    {q C c : ℝ} (hq : 0<q) (hq' : q≤3/8) (hC : 0<C) (hc : 0≤c)
    {K : Set ℂ} (hSphere : sphere z R⊆K) (hDecay : GaussianBoxBlockDecay W K q C c) :
    let μ := matrixLaw W (m+3)
    let S := ball z R
    let e := ringCutCollarEmbedding W hr hh
    let fL := ringCutSuffixEmbedding W hr
    let fR := ringCutPrefixEmbedding W hr
    (∫⁻ A, ENNReal.ofReal |(eigenvalueCountIn A S:ℝ)-(eigenvalueCountIn (cutPeriodicWrap A) S:ℝ)| ∂μ)≤
      ENNReal.ofReal (R*(((m+3)*W+(2*h+2*h)*W:ℕ):ℝ)*
        (2880*(max 1 C)^2*(W:ℝ)^39*Real.exp (-(c/9)*(↑(h-1):ℝ)/W)))+
      (∫⁻ A, ENNReal.ofReal (eigenvalueCountIn (A.submatrix e e) S:ℝ) ∂μ)+
      (∫⁻ A, ENNReal.ofReal
        ((eigenvalueCountIn ((cutPeriodicWrap A).submatrix fL fL) S:ℝ)+
          (eigenvalueCountIn ((cutPeriodicWrap A).submatrix fR fR) S:ℝ)) ∂μ) :=
  lintegral_ringCut_count_sub_le hW hh hr (SpectralCountRegion.disk z R hR) hq hq' hC hc hSphere hDecay

end NHBandPoisson
