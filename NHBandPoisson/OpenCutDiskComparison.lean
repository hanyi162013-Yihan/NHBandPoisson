module

public import NHBandPoisson.OpenCutBoxFamilies
public import NHBandPoisson.AugmentedCountTransfer

/-! One cut of an open path changes its expected disk count by the
collar counts and an exponentially small trace error. -/

@[expose] public section

open MeasureTheory Metric
open scoped Matrix ENNReal BigOperators

namespace NHBandPoisson

variable {W L M h : ℕ}

private theorem sum_fin_three {E : Type*} [AddCommMonoid E] (f : Fin 3 → E) :
    (∑ i, f i)=f 0+f 1+f 2 := by
  simp [Fin.sum_univ_succ,add_assoc]

set_option maxHeartbeats 1300000 in
theorem lintegral_openCut_count_sub_le
    (hW : 0<W) (hh : 0<h) (hL : 2*h≤L) (hM : 2*h≤M) (U : SpectralCountRegion)
    {q C c : ℝ} (hq : 0<q) (hq' : q≤3/8) (hC : 0<C) (hc : 0≤c)
    {K : Set ℂ} (hBoundary : U.boundary⊆K) (hDecay : GaussianBoxBlockDecay W K q C c) :
    let μ := openMatrixLaw W (L+M)
    let S := U.interior
    let eL := pathSplitLeftEmbedding W L M
    let eR := pathSplitRightEmbedding W L M
    let e := openCutCollarEmbedding W hL hM
    let fL := openCutLeftCollarEmbedding W hL
    let fR := openCutRightCollarEmbedding W hM
    (∫⁻ A, ENNReal.ofReal
      |(eigenvalueCountIn A S:ℝ)-
        ((eigenvalueCountIn (A.submatrix eL eL) S:ℝ)+(eigenvalueCountIn (A.submatrix eR eR) S:ℝ))| ∂μ)≤
      ENNReal.ofReal (U.factor*(((L+M)*W+(2*h+2*h)*W:ℕ):ℝ)*
        (1440*(max 1 C)^2*(W:ℝ)^39*Real.exp (-(c/9)*h/W)))+
      (∫⁻ A, ENNReal.ofReal (eigenvalueCountIn (A.submatrix e e) S:ℝ) ∂μ)+
      (∫⁻ A, ENNReal.ofReal
        ((eigenvalueCountIn ((A.submatrix eL eL).submatrix fL fL) S:ℝ)+
          (eigenvalueCountIn ((A.submatrix eR eR).submatrix fR fR) S:ℝ)) ∂μ) := by
  let Ω := BandMatrix W (L+M)
  let μ := openMatrixLaw W (L+M)
  let S := U.interior
  let eL := pathSplitLeftEmbedding W L M
  let eR := pathSplitRightEmbedding W L M
  let e := openCutCollarEmbedding W hL hM
  let fL := openCutLeftCollarEmbedding W hL
  let fR := openCutRightCollarEmbedding W hM
  let E := 1440*(max 1 C)^2*(W:ℝ)^39*Real.exp (-(c/9)*h/W)
  let n := ((L+M)*W+(2*h+2*h)*W:ℕ)
  let a (A : Ω) : ℝ := eigenvalueCountIn A S
  let b (A : Ω) : ℝ := (eigenvalueCountIn (A.submatrix eL eL) S:ℝ)+(eigenvalueCountIn (A.submatrix eR eR) S:ℝ)
  let d (A : Ω) : ℝ := (eigenvalueCountIn ((A.submatrix eL eL).submatrix fL fL) S:ℝ)+
    (eigenvalueCountIn ((A.submatrix eR eR).submatrix fR fR) S:ℝ)
  let k (A : Ω) : ℝ := eigenvalueCountIn (A.submatrix e e) S
  let source (i : Fin 3) (A : Ω) := openCutAugmentedSource hL hM A i
  let target (i : Fin 3) (A : Ω) := openCutAugmentedTarget hL hM A i
  have hSource (i : Fin 3) : Measurable (source i) := (measurePreserving_openCutAugmentedSource hL hM i).measurable
  have hTarget (i : Fin 3) : Measurable (target i) := (measurePreserving_openCutAugmentedTarget hL hM i).measurable
  have hs (A : Ω) : (boxFamilyEigenvalueCount (openCutAugmentedSourceSizes L M h) (fun i ↦ source i A) S:ℝ)=a A+d A := by
    unfold boxFamilyEigenvalueCount
    rw [sum_fin_three,Nat.cast_add,Nat.cast_add]
    change a A+(eigenvalueCountIn ((A.submatrix eL eL).submatrix fL fL) S:ℝ)+
      (eigenvalueCountIn ((A.submatrix eR eR).submatrix fR fR) S:ℝ)=_
    unfold d
    ring
  have ht (A : Ω) : (boxFamilyEigenvalueCount (openCutAugmentedTargetSizes L M h) (fun i ↦ target i A) S:ℝ)=b A+k A := by
    unfold boxFamilyEigenvalueCount
    rw [sum_fin_three,Nat.cast_add,Nat.cast_add]
    rfl
  have hTrace w (hw : w∈U.boundary) :
      (∫⁻ A, ENNReal.ofReal ‖boxFamilyResolventTrace (openCutAugmentedSourceSizes L M h) (fun i ↦ source i A) w-
        boxFamilyResolventTrace (openCutAugmentedTargetSizes L M h) (fun i ↦ target i A) w‖ ∂μ)≤
        ENNReal.ofReal ((n:ℝ)*E) := by
    have hAugmentedTrace := lintegral_openCut_augmentedTraceDifference_le hW hL hM w hq hq' hC hc (hBoundary hw) hDecay
    have hA (A : Ω) :
        boxFamilyResolventTrace (openCutAugmentedSourceSizes L M h) (fun i ↦ source i A) w-
          boxFamilyResolventTrace (openCutAugmentedTargetSizes L M h) (fun i ↦ target i A) w=
        (shiftedBandMatrix A w)⁻¹.trace-
          ((shiftedBandMatrix (A.submatrix eL eL) w)⁻¹.trace+(shiftedBandMatrix (A.submatrix eR eR) w)⁻¹.trace)+
          ((shiftedBandMatrix ((A.submatrix eL eL).submatrix fL fL) w)⁻¹.trace+
            (shiftedBandMatrix ((A.submatrix eR eR).submatrix fR fR) w)⁻¹.trace)-
          (shiftedBandMatrix (A.submatrix e e) w)⁻¹.trace := by
      unfold boxFamilyResolventTrace
      rw [sum_fin_three,sum_fin_three]
      change (shiftedBandMatrix A w)⁻¹.trace+
        (shiftedBandMatrix ((A.submatrix eL eL).submatrix fL fL) w)⁻¹.trace+
        (shiftedBandMatrix ((A.submatrix eR eR).submatrix fR fR) w)⁻¹.trace-
        ((shiftedBandMatrix (A.submatrix eL eL) w)⁻¹.trace+(shiftedBandMatrix (A.submatrix eR eR) w)⁻¹.trace+
          (shiftedBandMatrix (A.submatrix e e) w)⁻¹.trace)=_
      ring
    simp_rw [hA]
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg n),ENNReal.ofReal_natCast]
    exact hAugmentedTrace
  have hE : 0≤E := by unfold E; positivity
  have hAugmentedCount := U.trace_bound μ (openCutAugmentedSourceSizes L M h)
    (openCutAugmentedTargetSizes L M h) source target hSource hTarget (by positivity : 0≤(n:ℝ)*E)
    (ae_openCutAugmentedSource_eigenvalues_avoid_set hW hh hL hM U.measurable_boundary U.volume_boundary)
    (ae_openCutAugmentedTarget_eigenvalues_avoid_set hW hh hL hM U.measurable_boundary U.volume_boundary) hTrace
  change
    (∫⁻ A : Ω, ENNReal.ofReal
      |(boxFamilyEigenvalueCount (openCutAugmentedSourceSizes L M h) (fun i ↦ source i A) S:ℝ)-
        (boxFamilyEigenvalueCount (openCutAugmentedTargetSizes L M h) (fun i ↦ target i A) S:ℝ)| ∂μ)≤
      ENNReal.ofReal (U.factor*((n:ℝ)*E)) at hAugmentedCount
  simp_rw [hs,ht] at hAugmentedCount
  have ha : Measurable a := measurable_eigenvalueCountIn_real U.measurable_interior
  have hb : Measurable b := (((measurable_eigenvalueCountIn_real U.measurable_interior).comp
    (continuous_id.matrix_submatrix eL eL).measurable).add
      ((measurable_eigenvalueCountIn_real U.measurable_interior).comp (continuous_id.matrix_submatrix eR eR).measurable))
  have hk : Measurable k := (measurable_eigenvalueCountIn_real U.measurable_interior).comp (continuous_id.matrix_submatrix e e).measurable
  have hd : Measurable d := (((measurable_eigenvalueCountIn_real U.measurable_interior).comp
    ((continuous_id.matrix_submatrix fL fL).comp (continuous_id.matrix_submatrix eL eL)).measurable).add
      ((measurable_eigenvalueCountIn_real U.measurable_interior).comp
        ((continuous_id.matrix_submatrix fR fR).comp (continuous_id.matrix_submatrix eR eR)).measurable))
  have h' := lintegral_abs_count_sub_le_augmented μ a b k d ha hb hk hd (fun _ ↦ by unfold k; positivity)
    (fun _ ↦ by unfold d; positivity) _ hAugmentedCount
  simpa only [a,b,k,d,E,n,μ,S,mul_assoc] using h'


theorem lintegral_openCut_diskCount_sub_le
    (hW : 0<W) (hh : 0<h) (hL : 2*h≤L) (hM : 2*h≤M) (z : ℂ) {R : ℝ} (hR : 0≤R)
    {q C c : ℝ} (hq : 0<q) (hq' : q≤3/8) (hC : 0<C) (hc : 0≤c)
    {K : Set ℂ} (hSphere : sphere z R⊆K) (hDecay : GaussianBoxBlockDecay W K q C c) :
    let μ := openMatrixLaw W (L+M)
    let S := ball z R
    let eL := pathSplitLeftEmbedding W L M
    let eR := pathSplitRightEmbedding W L M
    let e := openCutCollarEmbedding W hL hM
    let fL := openCutLeftCollarEmbedding W hL
    let fR := openCutRightCollarEmbedding W hM
    (∫⁻ A, ENNReal.ofReal
      |(eigenvalueCountIn A S:ℝ)-
        ((eigenvalueCountIn (A.submatrix eL eL) S:ℝ)+(eigenvalueCountIn (A.submatrix eR eR) S:ℝ))| ∂μ)≤
      ENNReal.ofReal (R*(((L+M)*W+(2*h+2*h)*W:ℕ):ℝ)*
        (1440*(max 1 C)^2*(W:ℝ)^39*Real.exp (-(c/9)*h/W)))+
      (∫⁻ A, ENNReal.ofReal (eigenvalueCountIn (A.submatrix e e) S:ℝ) ∂μ)+
      (∫⁻ A, ENNReal.ofReal
        ((eigenvalueCountIn ((A.submatrix eL eL).submatrix fL fL) S:ℝ)+
          (eigenvalueCountIn ((A.submatrix eR eR).submatrix fR fR) S:ℝ)) ∂μ) :=
  lintegral_openCut_count_sub_le hW hh hL hM (SpectralCountRegion.disk z R hR) hq hq' hC hc hSphere hDecay

end NHBandPoisson
