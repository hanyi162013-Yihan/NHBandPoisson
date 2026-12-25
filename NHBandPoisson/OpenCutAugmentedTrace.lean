module

public import NHBandPoisson.OpenCutCollarGeometry
public import NHBandPoisson.AugmentedTracePairing

/-! The augmented traces of an open path and its two cut pieces differ
by an exponentially small first moment. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal BigOperators

namespace NHBandPoisson

variable {W L M h : ℕ}

set_option maxHeartbeats 1400000 in
theorem lintegral_openCut_augmentedTraceDifference_le
    (hW : 0<W) (hL : 2*h≤L) (hM : 2*h≤M) (z : ℂ)
    {q C c : ℝ} (hq : 0<q) (hq' : q≤3/8) (hC : 0<C) (hc : 0≤c)
    {K : Set ℂ} (hz : z∈K) (hDecay : GaussianBoxBlockDecay W K q C c) :
    let eL := pathSplitLeftEmbedding W L M
    let eR := pathSplitRightEmbedding W L M
    let e := openCutCollarEmbedding W hL hM
    let fL := openCutLeftCollarEmbedding W hL
    let fR := openCutRightCollarEmbedding W hM
    (∫⁻ A, ENNReal.ofReal ‖
      (shiftedBandMatrix A z)⁻¹.trace-
        ((shiftedBandMatrix (A.submatrix eL eL) z)⁻¹.trace+(shiftedBandMatrix (A.submatrix eR eR) z)⁻¹.trace)+
        ((shiftedBandMatrix ((A.submatrix eL eL).submatrix fL fL) z)⁻¹.trace+
          (shiftedBandMatrix ((A.submatrix eR eR).submatrix fR fR) z)⁻¹.trace)-
        (shiftedBandMatrix (A.submatrix e e) z)⁻¹.trace‖ ∂openMatrixLaw W (L+M))≤
      (((L+M)*W+(2*h+2*h)*W:ℕ):ℝ≥0∞)*
        ENNReal.ofReal (1440*(max 1 C)^2*(W:ℝ)^39*Real.exp (-(c/9)*h/W)) := by
  classical
  let eL := pathSplitLeftEmbedding W L M
  let eR := pathSplitRightEmbedding W L M
  let e := openCutCollarEmbedding W hL hM
  let fL := openCutLeftCollarEmbedding W hL
  let fR := openCutRightCollarEmbedding W hM
  let gL := pathSplitLeftEmbedding W (2*h) (2*h)
  let gR := pathSplitRightEmbedding W (2*h) (2*h)
  let s := openCutNearCollarSites W h
  let Ω := BandMatrix W (L+M)
  let μ := openMatrixLaw W (L+M)
  let XL (A : Ω) := A.submatrix eL eL
  let XR (A : Ω) := A.submatrix eR eR
  let XC (A : Ω) := A.submatrix e e
  let XCL (A : Ω) := (XL A).submatrix fL fL
  let XCR (A : Ω) := (XR A).submatrix fR fR
  let E := ENNReal.ofReal (1440*(max 1 C)^2*(W:ℝ)^39*Real.exp (-(c/9)*h/W))
  let Xg (x : Site W (L+M)) (A : Ω) := boxGreenEntry z x x A
  let Yg : Site W (L+M) → Ω → ℂ := pathSplitFunction
    (fun i A ↦ boxGreenEntry z i i (XL A)) (fun j A ↦ boxGreenEntry z j j (XR A))
  let Ycg : Site W (2*h+2*h) → Ω → ℂ := pathSplitFunction
    (fun i A ↦ boxGreenEntry z i i (XCL A)) (fun j A ↦ boxGreenEntry z j j (XCR A))
  let Xcg (x : Site W (2*h+2*h)) (A : Ω) := boxGreenEntry z x x (XC A)
  have hXL : MeasurePreserving XL μ (openMatrixLaw W L) := measurePreserving_openIntervalRestriction W 0 (by omega)
  have hXR : MeasurePreserving XR μ (openMatrixLaw W M) := measurePreserving_openIntervalRestriction W L (by omega)
  have hXC : MeasurePreserving XC μ (openMatrixLaw W (2*h+2*h)) :=
    measurePreserving_openIntervalRestriction W (L-2*h) (by omega)
  have hXCL : Measurable XCL := (continuous_id.matrix_submatrix fL fL).measurable.comp hXL.measurable
  have hXCR : Measurable XCR := (continuous_id.matrix_submatrix fR fR).measurable.comp hXR.measurable
  have hXg (i : Site W (L+M)) : Measurable (Xg i) := measurable_boxGreenEntry z i i
  have hXcg (j : Site W (2*h+2*h)) : Measurable (Xcg j) := (measurable_boxGreenEntry z j j).comp hXC.measurable
  have hYg (x : Site W (L+M)) : Measurable (Yg x) := measurable_pathSplitFunction_apply _ _
    (fun i ↦ (measurable_boxGreenEntry z i i).comp hXL.measurable)
    (fun j ↦ (measurable_boxGreenEntry z j j).comp hXR.measurable) x
  have hYcg (x : Site W (2*h+2*h)) : Measurable (Ycg x) := measurable_pathSplitFunction_apply _ _
    (fun i ↦ (measurable_boxGreenEntry z i i).comp hXCL)
    (fun j ↦ (measurable_boxGreenEntry z j j).comp hXCR) x
  have hCL (A : Ω) : (XC A).submatrix gL gL=XCL A := by
    have h : (e ∘ gL : Site W (2*h) → Site W (L+M)) = eL ∘ fL :=
      congrArg (fun E : Site W (2*h) ↪ Site W (L+M) ↦ (E : Site W (2*h) → Site W (L+M)))
        (openCutCollar_leftHalf_comp (W := W) hL hM)
    simp only [XC,XCL,XL,Matrix.submatrix_submatrix,h]
  have hCR (A : Ω) : (XC A).submatrix gR gR=XCR A := by
    have h : (e ∘ gR : Site W (2*h) → Site W (L+M)) = eR ∘ fR :=
      congrArg (fun E : Site W (2*h) ↪ Site W (L+M) ↦ (E : Site W (2*h) → Site W (L+M)))
        (openCutCollar_rightHalf_comp (W := W) hL hM)
    simp only [XC,XCR,XR,Matrix.submatrix_submatrix,h]
  have hBase (x : Site W (L+M)) (hx : x∉s.map e) :
      (∫⁻ A, ENNReal.ofReal ‖Xg x A-Yg x A‖ ∂μ)≤E := by
    obtain ⟨i,rfl⟩ | ⟨j,rfl⟩ := exists_pathSplitEmbedding_eq x
    · have hi := openCutLeftSite_dist_of_far hL hM i hx
      have hYi : Yg (pathSplitLeftEmbedding W L M i)=fun A ↦ boxGreenEntry z i i (XL A) :=
        pathSplitFunction_left _ _ i
      rw [hYi]
      simpa only [Xg,boxIntervalGreenDifference,XL,eL,pathSplitLeftEmbedding,μ,E] using
        lintegral_openPrefixGreenDiagonal_norm_le hW z (by omega : 0+L≤L+M) i h
          hq hq' hC hc hz hDecay hi
    · have hj := openCutRightSite_dist_of_far hL hM j hx
      have hYj : Yg (pathSplitRightEmbedding W L M j)=fun A ↦ boxGreenEntry z j j (XR A) :=
        pathSplitFunction_right _ _ j
      rw [hYj]
      simpa only [Xg,boxIntervalGreenDifference,XR,eR,pathSplitRightEmbedding,μ,E] using
        lintegral_openSuffixGreenDiagonal_norm_le hW z L (le_refl _) rfl j h
          hq hq' hC hc hz hDecay hj
  have hCollar (x : Site W (2*h+2*h)) (hx : x∉s) :
      (∫⁻ A, ENNReal.ofReal ‖Ycg x A-Xcg x A‖ ∂μ)≤E := by
    obtain ⟨i,rfl⟩ | ⟨j,rfl⟩ := exists_pathSplitEmbedding_eq x
    · have hNear := mt mem_openCutNearCollarSites.mpr hx
      rw [pathSplitLeftEmbedding_block_val] at hNear
      have hi : h≤2*h-1-i.1.val := by have := i.1.isLt; omega
      have hLoc := lintegral_openPrefixGreenDiagonal_norm_le hW z (by omega : 0+2*h≤2*h+2*h) i h
        hq hq' hC hc hz hDecay hi
      let F (A : BandMatrix W (2*h+2*h)) := ENNReal.ofReal ‖boxIntervalGreenDifference gL z i i A‖
      have hF : Measurable F := ENNReal.measurable_ofReal.comp (measurable_boxIntervalGreenDifference gL z i i).norm
      have ht := (hXC.lintegral_comp hF).trans_le hLoc
      simpa only [F,boxIntervalGreenDifference,hCL,Ycg,Xcg,pathSplitFunction_left,norm_sub_rev] using ht
    · have hNear := mt mem_openCutNearCollarSites.mpr hx
      rw [pathSplitRightEmbedding_block_val] at hNear
      have hj : h≤j.1.val := by omega
      have hLoc := lintegral_openSuffixGreenDiagonal_norm_le hW z (2*h) (le_refl _) rfl j h
        hq hq' hC hc hz hDecay hj
      let F (A : BandMatrix W (2*h+2*h)) := ENNReal.ofReal ‖boxIntervalGreenDifference gR z j j A‖
      have hF : Measurable F := ENNReal.measurable_ofReal.comp (measurable_boxIntervalGreenDifference gR z j j).norm
      have ht := (hXC.lintegral_comp hF).trans_le hLoc
      simpa only [F,boxIntervalGreenDifference,hCR,Ycg,Xcg,pathSplitFunction_right,norm_sub_rev] using ht
  have hSwap₁ (x : Site W (2*h+2*h)) (hx : x∈s) :
      (∫⁻ A, ENNReal.ofReal ‖Xg (e x) A-Xcg x A‖ ∂μ)≤E := by
    exact lintegral_openIntervalGreenDiagonal_norm_le hW z (L-2*h) (by omega) x h
      hq hq' hC hc hz hDecay (fun u v huv ↦ (openCutNearCollarSites_dist_to_ends x hx).trans
        (blockDistanceToIntervalEnds_le x u (openAdjacent_intervalExterior_boundary (L-2*h) _ u v huv)))
  have hSwap₂ (x : Site W (2*h+2*h)) (hx : x∈s) :
      (∫⁻ A, ENNReal.ofReal ‖Ycg x A-Yg (e x) A‖ ∂μ)≤E := by
    obtain ⟨i,rfl⟩ | ⟨j,rfl⟩ := exists_pathSplitEmbedding_eq x
    · have hNear := mem_openCutNearCollarSites.mp hx
      rw [pathSplitLeftEmbedding_block_val] at hNear
      have hLoc := lintegral_openSuffixGreenDiagonal_norm_le hW z (L-2*h)
        (by omega : L-2*h+2*h≤L) (by omega : L-2*h+2*h=L) i h hq hq' hC hc hz hDecay hNear.1
      let F (A : BandMatrix W L) := ENNReal.ofReal ‖boxIntervalGreenDifference fL z i i A‖
      have hF : Measurable F := ENNReal.measurable_ofReal.comp (measurable_boxIntervalGreenDifference fL z i i).norm
      have ht := (hXL.lintegral_comp hF).trans_le hLoc
      have he : e (gL i)=eL (fL i) := DFunLike.congr_fun (openCutCollar_leftHalf_comp (W := W) hL hM) i
      have hY (A : Ω) : Yg (e (gL i)) A=boxGreenEntry z (fL i) (fL i) (XL A) := by
        rw [he]
        simp only [Yg,eL,pathSplitFunction_left]
      have hYC (A : Ω) : Ycg (gL i) A=boxGreenEntry z i i (XCL A) := by
        simp only [Ycg,gL,pathSplitFunction_left]
      change (∫⁻ A, ENNReal.ofReal ‖Ycg (gL i) A-Yg (e (gL i)) A‖ ∂μ)≤E
      simp_rw [hY,hYC,norm_sub_rev]
      exact ht
    · have hNear := mem_openCutNearCollarSites.mp hx
      rw [pathSplitRightEmbedding_block_val] at hNear
      have hj : h≤2*h-1-j.1.val := by have := j.1.isLt; omega
      have hLoc := lintegral_openPrefixGreenDiagonal_norm_le hW z (by omega : 0+2*h≤M) j h
        hq hq' hC hc hz hDecay hj
      let F (A : BandMatrix W M) := ENNReal.ofReal ‖boxIntervalGreenDifference fR z j j A‖
      have hF : Measurable F := ENNReal.measurable_ofReal.comp (measurable_boxIntervalGreenDifference fR z j j).norm
      have ht := (hXR.lintegral_comp hF).trans_le hLoc
      have he : e (gR j)=eR (fR j) := DFunLike.congr_fun (openCutCollar_rightHalf_comp (W := W) hL hM) j
      have hY (A : Ω) : Yg (e (gR j)) A=boxGreenEntry z (fR j) (fR j) (XR A) := by
        rw [he]
        simp only [Yg,eR,pathSplitFunction_right]
      have hYC (A : Ω) : Ycg (gR j) A=boxGreenEntry z j j (XCR A) := by
        simp only [Ycg,gR,pathSplitFunction_right]
      change (∫⁻ A, ENNReal.ofReal ‖Ycg (gR j) A-Yg (e (gR j)) A‖ ∂μ)≤E
      simp_rw [hY,hYC,norm_sub_rev]
      exact ht
  have hResult := lintegral_norm_augmentedTraceDifference_le μ e s Xg Yg Ycg Xcg
    hXg hYg hYcg hXcg E hBase hCollar hSwap₁ hSwap₂
  simpa only [Xg,Yg,Ycg,Xcg,sum_pathSplitFunction_apply,boxGreenEntry,XL,XR,XC,XCL,XCR,μ,E,eL,eR,e,fL,fR,
    Matrix.trace,Matrix.diag,Fintype.card_prod,Fintype.card_fin] using hResult

end NHBandPoisson
