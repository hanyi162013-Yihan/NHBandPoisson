module

public import NHBandPoisson.RingCutCollarGeometry
public import NHBandPoisson.AugmentedTracePairing

/-! Opening the periodic seam admits the same augmentation as cutting
an open path. Far sites are compared through the common interior. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal BigOperators

namespace NHBandPoisson

variable {W m h : ℕ}

set_option maxHeartbeats 1100000 in
theorem lintegral_ringCut_augmentedTraceDifference_le
    (hW : 0<W) (hh : 0<h) (hr : 2*h+2*h<m+3) (z : ℂ)
    {q C c : ℝ} (hq : 0<q) (hq' : q≤3/8) (hC : 0<C) (hc : 0≤c)
    {K : Set ℂ} (hz : z∈K) (hDecay : GaussianBoxBlockDecay W K q C c) :
    let e := ringCutCollarEmbedding W hr hh
    let fL := ringCutSuffixEmbedding W hr
    let fR := ringCutPrefixEmbedding W hr
    (∫⁻ A, ENNReal.ofReal ‖
      (shiftedBandMatrix A z)⁻¹.trace-(shiftedBandMatrix (cutPeriodicWrap A) z)⁻¹.trace+
        ((shiftedBandMatrix ((cutPeriodicWrap A).submatrix fL fL) z)⁻¹.trace+
          (shiftedBandMatrix ((cutPeriodicWrap A).submatrix fR fR) z)⁻¹.trace)-
        (shiftedBandMatrix (A.submatrix e e) z)⁻¹.trace‖ ∂matrixLaw W (m+3))≤
      (((m+3)*W+(2*h+2*h)*W:ℕ):ℝ≥0∞)*
        ENNReal.ofReal (2880*(max 1 C)^2*(W:ℝ)^39*Real.exp (-(c/9)*(↑(h-1):ℝ)/W)) := by
  classical
  let ℓ := m+3
  let Ω := BandMatrix W ℓ
  let μ := matrixLaw W ℓ
  let e := ringCutCollarEmbedding W hr hh
  let fL := ringCutSuffixEmbedding W hr
  let fR := ringCutPrefixEmbedding W hr
  let gL := pathSplitLeftEmbedding W (2*h) (2*h)
  let gR := pathSplitRightEmbedding W (2*h) (2*h)
  let s := openCutNearCollarSites W h
  let Y : Ω → Ω := cutPeriodicWrap
  let XC (A : Ω) := A.submatrix e e
  let YCL (A : Ω) := (Y A).submatrix fL fL
  let YCR (A : Ω) := (Y A).submatrix fR fR
  let E := ENNReal.ofReal (1440*(max 1 C)^2*(W:ℝ)^39*Real.exp (-(c/9)*(↑(h-1):ℝ)/W))
  let Xg (x : Site W ℓ) (A : Ω) := boxGreenEntry z x x A
  let Yg (x : Site W ℓ) (A : Ω) := boxGreenEntry z x x (Y A)
  let Xcg (x : Site W (2*h+2*h)) (A : Ω) := boxGreenEntry z x x (XC A)
  let Ycg : Site W (2*h+2*h) → Ω → ℂ := pathSplitFunction
    (fun i A ↦ boxGreenEntry z i i (YCL A)) (fun j A ↦ boxGreenEntry z j j (YCR A))
  have hY : MeasurePreserving Y μ (openMatrixLaw W ℓ) := measurePreserving_cutPeriodicWrap W ℓ
  have hXC : MeasurePreserving XC μ (openMatrixLaw W (2*h+2*h)) :=
    measurePreserving_ringArcRestriction W (ringCutCollarStart hr hh) hr
  have hYCL : Measurable YCL := (continuous_id.matrix_submatrix fL fL).measurable.comp hY.measurable
  have hYCR : Measurable YCR := (continuous_id.matrix_submatrix fR fR).measurable.comp hY.measurable
  have hXg (i : Site W ℓ) : Measurable (Xg i) := measurable_boxGreenEntry z i i
  have hYg (i : Site W ℓ) : Measurable (Yg i) := (measurable_boxGreenEntry z i i).comp hY.measurable
  have hXcg (j : Site W (2*h+2*h)) : Measurable (Xcg j) := (measurable_boxGreenEntry z j j).comp hXC.measurable
  have hYcg (x : Site W (2*h+2*h)) : Measurable (Ycg x) := measurable_pathSplitFunction_apply _ _
    (fun i ↦ (measurable_boxGreenEntry z i i).comp hYCL)
    (fun j ↦ (measurable_boxGreenEntry z j j).comp hYCR) x
  have heL (i : Site W (2*h)) : e (gL i)=fL i :=
    DFunLike.congr_fun (ringCutCollar_leftHalf_comp (W := W) hr hh) i
  have heR (j : Site W (2*h)) : e (gR j)=fR j :=
    DFunLike.congr_fun (ringCutCollar_rightHalf_comp (W := W) hr hh) j
  have hCL : ∀ᵐ A ∂μ, (XC A).submatrix gL gL=YCL A := by
    filter_upwards [ae_cutPeriodicWrap_intervalRestriction_eq (W := W) (ℓ-2*h)
      (by omega : ℓ-2*h+2*h≤ℓ) (by omega : 2*h<ℓ)] with A hA
    change YCL A=A.submatrix fL fL at hA
    simp only [XC,Matrix.submatrix_submatrix,Function.comp_def,heL,hA]
  have hCR : ∀ᵐ A ∂μ, (XC A).submatrix gR gR=YCR A := by
    filter_upwards [ae_cutPeriodicWrap_intervalRestriction_eq (W := W) 0
      (by omega : 0+2*h≤ℓ) (by omega : 2*h<ℓ)] with A hA
    change YCR A=A.submatrix fR fR at hA
    simp only [XC,Matrix.submatrix_submatrix,Function.comp_def,heR,hA]
  have hBase (x : Site W ℓ) (hx : x∉s.map e) :
      (∫⁻ A, ENNReal.ofReal ‖Xg x A-Yg x A‖ ∂μ)≤E+E := by
    obtain ⟨y,rfl,hy⟩ := exists_ringCutInteriorSite hr hh x hx
    have hClose (u : Site W (m+1)) (hu : u∈intervalBoundarySites W (m+1)) :
        h-1≤openBlockDistance y.1 u.1 := hy.trans (blockDistanceToIntervalEnds_le y u hu)
    have ht : 1+(m+1)≤m+3 := by omega
    have hu : m+1<m+3 := by omega
    exact lintegral_boxGreenDiagonal_sub_le_of_sharedInterval μ μ (openMatrixLaw W ℓ)
      id Y (MeasurePreserving.id μ) hY (boxIntervalSiteEmbedding W 1 ht) (boxIntervalSiteEmbedding W 1 ht) y z
      (by filter_upwards [ae_cutPeriodicWrap_intervalRestriction_eq (W := W) 1 ht hu] with A hA; exact hA.symm)
      E E
      (lintegral_ringIntervalGreenDiagonal_norm_le hW z 1 ht hu y (h-1) hq hq' hC hc hz hDecay
        (fun u v huv ↦ hClose u (adjacent_intervalExterior_boundary 1 ht u v huv)))
      (lintegral_openIntervalGreenDiagonal_norm_le hW z 1 ht y (h-1) hq hq' hC hc hz hDecay
        (fun u v huv ↦ hClose u (openAdjacent_intervalExterior_boundary 1 ht u v huv)))
  have hCollar (x : Site W (2*h+2*h)) (hx : x∉s) :
      (∫⁻ A, ENNReal.ofReal ‖Ycg x A-Xcg x A‖ ∂μ)≤E+E := by
    obtain ⟨i,rfl⟩ | ⟨j,rfl⟩ := exists_pathSplitEmbedding_eq x
    · have hNear := mt mem_openCutNearCollarSites.mpr hx
      rw [pathSplitLeftEmbedding_block_val] at hNear
      have hi : h-1≤2*h-1-i.1.val := by have := i.1.isLt; omega
      let F (A : BandMatrix W (2*h+2*h)) := ENNReal.ofReal ‖boxIntervalGreenDifference gL z i i A‖
      have hF : Measurable F := ENNReal.measurable_ofReal.comp (measurable_boxIntervalGreenDifference gL z i i).norm
      have hEq : (fun A ↦ ENNReal.ofReal ‖Ycg (gL i) A-Xcg (gL i) A‖) =ᵐ[μ] fun A ↦ F (XC A) := by
        filter_upwards [hCL] with A hA
        change (XC A).submatrix gL gL=YCL A at hA
        have hYi : Ycg (gL i) A=boxGreenEntry z i i (YCL A) := by simp only [Ycg,gL,pathSplitFunction_left]
        change ENNReal.ofReal ‖Ycg (gL i) A-Xcg (gL i) A‖=
          ENNReal.ofReal ‖Xcg (gL i) A-boxGreenEntry z i i ((XC A).submatrix gL gL)‖
        rw [hYi,hA,norm_sub_rev]
      rw [lintegral_congr_ae hEq,hXC.lintegral_comp hF]
      exact (lintegral_openPrefixGreenDiagonal_norm_le hW z (by omega : 0+2*h≤2*h+2*h) i
        (h-1) hq hq' hC hc hz hDecay hi).trans (le_self_add (a := E) (b := E))
    · have hNear := mt mem_openCutNearCollarSites.mpr hx
      rw [pathSplitRightEmbedding_block_val] at hNear
      have hj : h-1≤j.1.val := by omega
      let F (A : BandMatrix W (2*h+2*h)) := ENNReal.ofReal ‖boxIntervalGreenDifference gR z j j A‖
      have hF : Measurable F := ENNReal.measurable_ofReal.comp (measurable_boxIntervalGreenDifference gR z j j).norm
      have hEq : (fun A ↦ ENNReal.ofReal ‖Ycg (gR j) A-Xcg (gR j) A‖) =ᵐ[μ] fun A ↦ F (XC A) := by
        filter_upwards [hCR] with A hA
        change (XC A).submatrix gR gR=YCR A at hA
        have hYj : Ycg (gR j) A=boxGreenEntry z j j (YCR A) := by simp only [Ycg,gR,pathSplitFunction_right]
        change ENNReal.ofReal ‖Ycg (gR j) A-Xcg (gR j) A‖=
          ENNReal.ofReal ‖Xcg (gR j) A-boxGreenEntry z j j ((XC A).submatrix gR gR)‖
        rw [hYj,hA,norm_sub_rev]
      rw [lintegral_congr_ae hEq,hXC.lintegral_comp hF]
      exact (lintegral_openSuffixGreenDiagonal_norm_le hW z (2*h) (le_refl _) rfl j
        (h-1) hq hq' hC hc hz hDecay hj).trans (le_self_add (a := E) (b := E))
  have hSwap₁ (x : Site W (2*h+2*h)) (hx : x∈s) :
      (∫⁻ A, ENNReal.ofReal ‖Xg (e x) A-Xcg x A‖ ∂μ)≤E+E :=
    (lintegral_ringArcGreenDiagonal_norm_le hW z (ringCutCollarStart hr hh) hr x
      (h-1) hq hq' hC hc hz hDecay ((Nat.sub_le h 1).trans (openCutNearCollarSites_dist_to_ends x hx))).trans
      (le_self_add (a := E) (b := E))
  have hSwap₂ (x : Site W (2*h+2*h)) (hx : x∈s) :
      (∫⁻ A, ENNReal.ofReal ‖Ycg x A-Yg (e x) A‖ ∂μ)≤E+E := by
    obtain ⟨i,rfl⟩ | ⟨j,rfl⟩ := exists_pathSplitEmbedding_eq x
    · have hi := (mem_openCutNearCollarSites.mp hx).1
      rw [pathSplitLeftEmbedding_block_val] at hi
      let F (A : Ω) := ENNReal.ofReal ‖boxIntervalGreenDifference fL z i i A‖
      have hF : Measurable F := ENNReal.measurable_ofReal.comp (measurable_boxIntervalGreenDifference fL z i i).norm
      have hEq : (fun A ↦ ENNReal.ofReal ‖Ycg (gL i) A-Yg (e (gL i)) A‖)=(fun A ↦ F (Y A)) := by
        funext A
        have hYi : Ycg (gL i) A=boxGreenEntry z i i (YCL A) := by simp only [Ycg,gL,pathSplitFunction_left]
        change ENNReal.ofReal ‖Ycg (gL i) A-Yg (e (gL i)) A‖=
          ENNReal.ofReal ‖Yg (fL i) A-boxGreenEntry z i i (YCL A)‖
        rw [hYi,heL,norm_sub_rev]
      rw [hEq,hY.lintegral_comp hF]
      exact (lintegral_openSuffixGreenDiagonal_norm_le hW z (ℓ-2*h)
        (by omega : ℓ-2*h+2*h≤ℓ) (by omega : ℓ-2*h+2*h=ℓ) i (h-1)
        hq hq' hC hc hz hDecay ((Nat.sub_le h 1).trans hi)).trans (le_self_add (a := E) (b := E))
    · have hj := (mem_openCutNearCollarSites.mp hx).2
      rw [pathSplitRightEmbedding_block_val] at hj
      have hd : h-1≤2*h-1-j.1.val := by omega
      let F (A : Ω) := ENNReal.ofReal ‖boxIntervalGreenDifference fR z j j A‖
      have hF : Measurable F := ENNReal.measurable_ofReal.comp (measurable_boxIntervalGreenDifference fR z j j).norm
      have hEq : (fun A ↦ ENNReal.ofReal ‖Ycg (gR j) A-Yg (e (gR j)) A‖)=(fun A ↦ F (Y A)) := by
        funext A
        have hYj : Ycg (gR j) A=boxGreenEntry z j j (YCR A) := by simp only [Ycg,gR,pathSplitFunction_right]
        change ENNReal.ofReal ‖Ycg (gR j) A-Yg (e (gR j)) A‖=
          ENNReal.ofReal ‖Yg (fR j) A-boxGreenEntry z j j (YCR A)‖
        rw [hYj,heR,norm_sub_rev]
      rw [hEq,hY.lintegral_comp hF]
      exact (lintegral_openPrefixGreenDiagonal_norm_le hW z (by omega : 0+2*h≤ℓ)
        j (h-1) hq hq' hC hc hz hDecay hd).trans (le_self_add (a := E) (b := E))
  have hT := lintegral_norm_augmentedTraceDifference_le μ e s Xg Yg Ycg Xcg
    hXg hYg hYcg hXcg (E+E) hBase hCollar hSwap₁ hSwap₂
  have hE : E+E=ENNReal.ofReal (2880*(max 1 C)^2*(W:ℝ)^39*Real.exp (-(c/9)*(↑(h-1):ℝ)/W)) := by
    unfold E
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  rw [hE] at hT
  simpa only [Xg,Yg,Ycg,Xcg,sum_pathSplitFunction_apply,XC,Y,YCL,YCR,
    boxGreenEntry,Matrix.trace,Matrix.diag,Fintype.card_prod,Fintype.card_fin,ℓ,μ,e,fL,fR] using hT

end NHBandPoisson
