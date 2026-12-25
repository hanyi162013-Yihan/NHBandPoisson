module

public import NHBandPoisson.GrowingDensityAnnulus
public import NHBandPoisson.GrowingDensityReferenceRing
public import NHBandPoisson.RowMassRadialTail
public import NHBandPoisson.RingBlockRotation
public import NHBandPoisson.BoxIntervalGreenLocality
public import NHBandPoisson.SpectralBoundaryNull

/-! The actual disk fraction equals the complementary mean deleted-row
response at any ring site. It can be compared to the ordinary path
response by the diagonal Green function estimate. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Matrix
open scoped ENNReal

namespace NHBandPoisson

theorem exteriorGaussianRowAverage_ring_eq {W L : ℕ} (hW : 0<W) (hL : 0<L)
    (z : ℂ) (i j : Site W L) :
    exteriorGaussianRowAverage (fun p : Site W L×Site W L ↦ Adjacent p.1.1 p.2.1) z i =
      exteriorGaussianRowAverage (fun p : Site W L×Site W L ↦ Adjacent p.1.1 p.2.1) z j := by
  let _ : NeZero L := ⟨hL.ne'⟩
  let a := j.1-i.1
  let e : Site W L ≃ Site W L := (Equiv.addRight a).prodCongr (Equiv.swap i.2 j.2)
  have hEi : e i=j := by
    apply Prod.ext
    · change i.1+(j.1-i.1)=j.1
      abel
    · exact Equiv.swap_apply_left i.2 j.2
  let f (A : BandMatrix W L) := A.submatrix e e
  have hf : Measurable f := (continuous_id.matrix_submatrix e e).measurable
  have hμ : (matrixLaw W L).map f=matrixLaw W L :=
    supportedBoxLaw_map_reindex (fun p ↦ Adjacent p.1.1 p.2.1) e
      (fun u v ↦ adjacent_rotate_iff a u.1 v.1)
  have hComp (A : BandMatrix W L) : resolventRowResponse (f A) z i=resolventRowResponse A z j := by
    have hShift : shiftedBandMatrix (f A) z=(shiftedBandMatrix A z).submatrix e e :=
      (submatrix_shiftedBandMatrix A z e.toEmbedding).symm
    rw [resolventRowResponse,resolventRowResponse,hShift,← hEi]
    change 1+z*(Matrix.reindex e.symm e.symm (shiftedBandMatrix A z))⁻¹ i i=_
    rw [Matrix.inv_reindex]
    rfl
  rw [← integral_ringResolventRowResponse_eq_exterior hW z i,
    ← integral_ringResolventRowResponse_eq_exterior hW z j]
  have h := integral_map (μ:=matrixLaw W L) hf.aemeasurable
    (measurable_resolventRowResponse z i).aestronglyMeasurable
  rw [hμ] at h
  rw [h]
  exact integral_congr_ae (ae_of_all _ hComp)

theorem ringSpectralDiskFraction_eq_complement_exteriorGaussianRowAverage
    {W L : ℕ} (hW : 0<W) (hL : 0<L) (z : ℂ) (i : Site W L) :
    ringSpectralDiskFraction W L (‖z‖^2)=1-
      (exteriorGaussianRowAverage (fun p : Site W L×Site W L ↦ Adjacent p.1.1 p.2.1) z i).re := by
  let μ := expectedSpectrum (matrixLaw W L)
  let n := ((W*L:ℕ):ℝ)
  let T := closedBall (0:ℂ) ‖z‖
  let S := sphere (0:ℂ) ‖z‖
  let R j := exteriorGaussianRowAverage (fun p : Site W L×Site W L ↦ Adjacent p.1.1 p.2.1) z j
  have hTail : {w : ℂ | ‖z‖<‖w‖}=Tᶜ := by
    ext w
    simp [T,mem_closedBall,dist_zero_right]
  have hZero : μ S=0 := by
    unfold μ
    rw [expectedSpectrum_matrixLaw_apply hW hL isClosed_sphere.measurableSet,
      Measure.restrict_eq_zero.mpr (Measure.addHaar_sphere _ _ _),lintegral_zero_measure,mul_zero]
  have hBall : μ.real (ball (0:ℂ) ‖z‖)=μ.real T := by
    have hEq : ball (0:ℂ) ‖z‖=T\S := by
      ext w
      simp [T,S,mem_ball,dist_zero_right,lt_iff_le_and_ne]
    rw [hEq,measureReal_sdiff_null (show μ.real S=0 by rw [measureReal_def,hZero,ENNReal.toReal_zero])]
  have hMass : μ.real univ = n := by
    rw [measureReal_def]
    unfold μ expectedSpectrum n
    rw [Measure.finsetSum_apply]
    simp [Measure.map_apply (measurable_orderedEigenvalues.eval (a:=_)) MeasurableSet.univ,mul_comm]
  have hSum : (n:ℂ)*R i=(μ.real Tᶜ:ℂ) := by
    have h := sum_ringExteriorGaussianRowAverage_eq_spectralTail hW hL z
    rw [hTail] at h
    change (∑ j : Site W L,R j)=(μ.real Tᶜ:ℂ) at h
    simpa only [show ∀ j, R j=R i from fun j ↦ exteriorGaussianRowAverage_ring_eq hW hL z j i,
      Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,
      mul_comm (L:ℂ) (W:ℂ),Complex.ofReal_mul,Complex.ofReal_natCast,n] using h
  have hReal : n*(R i).re=μ.real Tᶜ := by
    simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using
      congrArg Complex.re hSum
  have hC : μ.real Tᶜ=n-μ.real T := by rw [measureReal_compl isClosed_closedBall.measurableSet,hMass]
  rw [ringSpectralDiskFraction,Real.sqrt_sq (norm_nonneg z)]
  change μ.real (ball (0:ℂ) ‖z‖)/n=1-(R i).re
  rw [hBall]
  apply (div_eq_iff (by unfold n; exact_mod_cast (Nat.mul_pos hW hL).ne')).mpr
  linarith only [hReal,hC]

theorem exists_ringSpectralDiskFraction_openRow_error {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ C>0, ∃ c>0, ∀ {W L r s : ℕ} (_hW : 0<W) (_hL : 3≤L) (_hCut : s+r≤L) (_hr : r<L)
      (x : Site W r) (z : ℂ), z∈bulk δ →
        |ringSpectralDiskFraction W L (‖z‖^2)-
          (1-(exteriorGaussianRowAverage (fun p : Site W r×Site W r ↦ OpenAdjacent p.1.1 p.2.1) z x).re)|≤
          C*(W:ℝ)^39*Real.exp (-c*(blockDistanceToIntervalEnds x.1:ℝ)/W) := by
  obtain ⟨C,hC,c,hc,hLoc⟩ := exists_boxIntervalGreenDiagonal_locality_allWidths hδ hδ'
  refine ⟨C,hC,c,hc,?_⟩
  intro W L r s hW hL hCut hr x z hz
  let e := boxIntervalSiteEmbedding W s hCut
  let F (A : BandMatrix W L) := A.submatrix e e
  let G (A : BandMatrix W L) := boxIntervalGreenDifference e z x x A
  let R (A : BandMatrix W L) := resolventRowResponse A z (e x)
  let S (A : BandMatrix W r) := resolventRowResponse A z x
  let P := exteriorGaussianRowAverage (fun p : Site W L×Site W L ↦ Adjacent p.1.1 p.2.1) z (e x)
  let Q := exteriorGaussianRowAverage (fun p : Site W r×Site W r ↦ OpenAdjacent p.1.1 p.2.1) z x
  let d := blockDistanceToIntervalEnds x.1
  let B := C*(W:ℝ)^39*Real.exp (-c*(d:ℝ)/W)
  have hF : Measurable F := (continuous_id.matrix_submatrix e e).measurable
  have hMap : (matrixLaw W L).map F=openMatrixLaw W r := matrixLaw_map_boxInterval W s hCut hr
  have hS : Integrable (fun A ↦ S (F A)) (matrixLaw W L) := by
    have hI := integrable_openResolventRowResponse hW z x
    change Integrable S (openMatrixLaw W r) at hI
    rw [← hMap] at hI
    exact hI.comp_measurable hF
  have hG : (∫⁻ A,ENNReal.ofReal ‖G A‖ ∂matrixLaw W L)≤ENNReal.ofReal B := by
    obtain ⟨m,rfl⟩ : ∃ m : ℕ,L=m+3 := ⟨L-3,by omega⟩
    exact (hLoc W hW z hz).2 m r s hCut hr x
  have hComp (A : BandMatrix W L) : R A-S (F A)=z*G A := by
    simp only [R,S,F,G,resolventRowResponse,boxIntervalGreenDifference,boxGreenEntry,mul_sub]
    ring
  have hEq : P-Q=∫ A,z*G A ∂matrixLaw W L := by
    have hInner := integral_map (μ:=matrixLaw W L) hF.aemeasurable
      (measurable_resolventRowResponse z x).aestronglyMeasurable
    rw [hMap,integral_openResolventRowResponse_eq_exterior hW z x] at hInner
    change Q=∫ A,S (F A) ∂matrixLaw W L at hInner
    change P-Q=_
    rw [show P=∫ A,R A ∂matrixLaw W L from (integral_ringResolventRowResponse_eq_exterior hW z (e x)).symm,
      hInner,← integral_sub (integrable_ringResolventRowResponse hW z (e x)) hS]
    exact integral_congr_ae (ae_of_all _ hComp)
  have hz₁ : ‖z‖≤1 := by
    have h := (Real.le_sqrt (norm_nonneg _) zero_le_one).mpr
      (show ‖z‖^2≤1 from (show ‖z‖^2≤1-δ from hz).trans (by linarith))
    simpa only [Real.sqrt_one] using h
  have hBound : ‖P-Q‖≤B := by
    rw [hEq]
    refine (norm_integral_le_lintegral_norm _).trans ?_
    have hInt : (∫⁻ A,ENNReal.ofReal ‖z*G A‖ ∂matrixLaw W L)≤ENNReal.ofReal B :=
      (lintegral_mono fun A ↦ ENNReal.ofReal_le_ofReal (by
        rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hz₁)).trans hG
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hInt).trans_eq
      (ENNReal.toReal_ofReal (by unfold B; positivity))
  rw [ringSpectralDiskFraction_eq_complement_exteriorGaussianRowAverage hW (by omega : 0<L) z (e x)]
  change |(1-P.re)-(1-Q.re)|≤B
  rw [show (1-P.re)-(1-Q.re)=-(P-Q).re by simp [Complex.sub_re],abs_neg]
  exact (Complex.abs_re_le_norm _).trans hBound

def growingDensityReferencePin (κ : ℝ) {W : ℕ} (j : Fin W) :
    Site W (growingDensityReferencePathBlocks κ W) :=
  (⟨⌈κ*(W:ℝ)*Real.log (2*(W:ℝ))⌉₊,by unfold growingDensityReferencePathBlocks; omega⟩,j)

theorem blockDistanceToIntervalEnds_growingDensityReferencePin (κ : ℝ) {W : ℕ} (j : Fin W) :
    blockDistanceToIntervalEnds (growingDensityReferencePin κ j).1=⌈κ*(W:ℝ)*Real.log (2*(W:ℝ))⌉₊ := by
  unfold blockDistanceToIntervalEnds growingDensityReferencePin growingDensityReferencePathBlocks
  simp only
  omega

theorem exists_growingDensityReferenceRing_openRow_error {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ K>0, ∃ C>0, ∀ κ≥K, ∀ W : ℕ, 0<W → ∀ j : Fin W, ∀ z∈bulk δ,
      let r := growingDensityReferencePathBlocks κ W
      let L := growingDensityReferenceRingBlocks κ W
      |ringSpectralDiskFraction W L (‖z‖^2)-
        (1-(exteriorGaussianRowAverage (fun p : Site W r×Site W r ↦ OpenAdjacent p.1.1 p.2.1)
          z (growingDensityReferencePin κ j)).re)|≤C*(W:ℝ)⁻¹^5 := by
  obtain ⟨C,hC,c,hc,hLoc⟩ := exists_ringSpectralDiskFraction_openRow_error hδ hδ'
  refine ⟨44/c,by positivity,C,hC,?_⟩
  intro κ hκ W hW j z hz r L
  let w := (W:ℝ)
  let p := growingDensityReferencePin κ j
  have hRw : r≥1 := by unfold r growingDensityReferencePathBlocks; omega
  have hRing : L=4*r := rfl
  have hL : 3≤L := by omega
  have hr : r<L := by omega
  have h := hLoc (s:=0) hW hL (by omega : 0+r≤L) hr p z hz
  have hw : 0<w := by unfold w; positivity
  have hw₁ : 1≤w := by unfold w; exact_mod_cast Nat.succ_le_iff.mpr hW
  have hκ' : (44:ℝ)≤c*κ := by simpa only [mul_comm] using (div_le_iff₀ hc).mp hκ
  have hlog : Real.log w≤Real.log (2*w) := Real.log_le_log hw (by linarith)
  have hLog₀ : 0≤Real.log w := Real.log_nonneg hw₁
  have hd : κ*w*Real.log (2*w)≤(blockDistanceToIntervalEnds p.1:ℝ) := by
    rw [blockDistanceToIntervalEnds_growingDensityReferencePin κ j]
    exact Nat.le_ceil _
  have hE : -c*(blockDistanceToIntervalEnds p.1:ℝ)/w≤-(44:ℝ)*Real.log w := by
    apply (div_le_iff₀ hw).mpr
    have hA : (44:ℝ)*Real.log w≤c*κ*Real.log (2*w) :=
      (mul_le_mul_of_nonneg_right hκ' hLog₀).trans (mul_le_mul_of_nonneg_left hlog (by positivity))
    have hA' := mul_le_mul_of_nonneg_right hA hw.le
    have hB := mul_le_mul_of_nonneg_left hd hc.le
    nlinarith only [hA',hB]
  apply h.trans
  calc
    _ ≤ C*w^39*Real.exp (-(44:ℝ)*Real.log w) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hE) (by positivity)
    _ = C*w⁻¹^5 := by
      rw [neg_mul,Real.exp_neg,show (44:ℝ)=((44:ℕ):ℝ) from rfl,Real.exp_nat_mul,
        Real.exp_log hw,show (44:ℕ)=39+5 from rfl,pow_add,_root_.mul_inv_rev,inv_pow]
      calc
        _ = (w^39*(w^39)⁻¹)*(C*(w^5)⁻¹) := by ac_rfl
        _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero _ hw.ne'),one_mul]

end NHBandPoisson
