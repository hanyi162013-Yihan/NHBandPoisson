module

public import NHBandPoisson.CrossoverBulkPhysicalSampledComparison
public import NHBandPoisson.CrossoverCenterPhysicalCovariance
public import NHBandPoisson.CrossoverPhysicalSpatialRegularBorder
public import NHBandPoisson.CrossoverBulkPinnedLagTrace
public import NHBandPoisson.GinibreRingAugmentedInverseSums
public import NHBandPoisson.CrossoverBulkBorderSourceModulus

/-! On a bounded frame tube the bulk bordered determinant is uniformly
bounded in the ring length and all strict sources in a fixed norm ball. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "G[" k "]" => ComplexUnitary F[k]
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "X[" k "," l "]" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)
local notation "P[" k "]" => F[k]×F[k]

set_option maxHeartbeats 12000000 in
theorem exists_crossoverBulkPhysicalBorderDeterminant_source_bounds_on_regularChart
    (k : ℕ) {δ K A : ℝ} (hδ : 0<δ) (hK : 1≤K) :
    ∃ u B d : ℝ,0<u ∧ 0<B ∧ 0<d ∧ ∀ {l : ℕ},3≤l+1 →
      ∀ (a : ℂ),δ≤1-‖a‖^2 → ∀ (z : F[k]→ℂ)
      (x : X[k,l]) (y : J[l]→G[k]) (S : J[l]→M[k]) (D T : M[k]) {W : ℝ},
      0<W → (l+1:ℝ)/W≤A → ‖D‖≤K → ‖T‖≤K →
      (∀ i,‖ginibreFramePhysicalPrefix x i‖≤K ∧ ‖(ginibreFramePhysicalPrefix x i)⁻¹‖≤K) →
      (∀ i,ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i)≤u) →
      (∀ i,‖S i-ginibreRingRadialShift z y i-((1-‖a‖^2:ℝ):ℂ) • (1:M[k])‖≤u) →
      (∀ i j,cyclicBlockDistance i j≤1 → ‖ginibreRingRelativeUnitary y i j-1‖≤u) →
        ‖crossoverBulkPhysicalBorderDeterminant a z x y S W D T‖≤B ∧
        ∀ D' T' : M[k],‖D'‖≤K → ‖T'‖≤K →
          max ‖D'-D‖ ‖T'-T‖≤d →
          ‖crossoverBulkPhysicalBorderDeterminant a z x y S W D' T'-
            crossoverBulkPhysicalBorderDeterminant a z x y S W D T‖≤B*max ‖D'-D‖ ‖T'-T‖ := by
  have hK₀ := zero_lt_one.trans_le hK
  obtain ⟨u₁,C,_,hu₁,hC,_,_,hGauge⟩ := exists_ginibreRingGaugedAugmented_inverse_sums_on_local_chart
    (k+1) (Nat.succ_pos k) hδ
  let u := min (1/(16*K^4)) (min (1/8) (u₁/8))
  have hu : 0<u := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  let K₁ := max K (2*K^2)
  have hK₁ : 1≤K₁ := hK.trans (le_max_left _ _)
  have hK₁₀ : 0≤K₁ := zero_le_one.trans hK₁
  let E := (k+1:ℝ)^8*K₁^4*(K₁^2+K₁^6)
  let A₀ := 2*(Fintype.card P[k]:ℝ)*C*E*Real.sqrt A
  let F₀ :=
    (Fintype.card (P[k]⊕P[k]):ℝ)+(1+C^2)*(2*((Fintype.card P[k]:ℝ)*K₁)^2)*(Fintype.card P[k]:ℝ)+
      2*C^2*(A*((k+1:ℝ)^6*K₁^2*(K₁+K₁^3))^2)
  let H := A*((k+1:ℝ)^6*K₁^2*(K₁+K₁^3))^2
  let L := Real.sqrt (C^2*(2*H))
  let B₁ := Real.exp (A₀*K)*(Real.exp (4*F₀+1)*L+2*Real.exp (F₀/2)*A₀)
  let B := Real.exp (A₀*K+F₀/2)+max 0 B₁
  have hA₀ : 0≤A₀ := by unfold A₀ E; positivity
  refine ⟨u,B,(A₀+1)⁻¹,hu,by unfold B; positivity,by positivity,?_⟩
  intro l hL a ha z x y S D T W hW hAsp hD hT hFrame hStep hShift hRel
  let Q₀ := ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
  let Q := ginibreRingFrameNormalScale l • Q₀
  let R (i : J[l]) := S i-ginibreRingRadialShift z y i
  let g := ginibrePhysicalFrameBackward x
  let h := ginibrePhysicalFrameForward x
  let G₀ := ginibreRingGaugedAugmented g h R y a
  let σ := (Real.sqrt ((l+1:ℝ)*W))⁻¹
  let Z (D T : M[k]) := crossoverCenterLiftedSourceResidual Q D T σ
  let Z₀ (D T : M[k]) := crossoverCenterLiftedSourceResidual Q₀ D T σ
  let B₀ (D T : M[k]) := crossoverPhysicalGaugedBorderNormalized x y G₀ (Z D T)
  have hu₈ : u≤1/8 := (min_le_right _ _).trans (min_le_left _ _)
  have hu₁' : u≤u₁/8 := (min_le_right _ _).trans (min_le_right _ _)
  have hu₁'' : u≤u₁ := hu₁'.trans (by linarith only [hu₁])
  have hSize i := ginibreRingClosedFrame_local_size x (fun j ↦ (hStep j).trans hu₈) i
  have hgu i : ‖g i-1‖≤u₁ := (hSize i).1.trans (by
    have h := hStep ((finRotate (l+1)).symm i)
    linarith only [h,hu₁'])
  have hhu i : ‖h i-1‖≤u₁ := (hSize i).2.trans (by linarith only [hStep i,hu₁',hu₁])
  obtain ⟨_,_,hInv,_,_,hRow⟩ := hGauge l a ha g h R y hgu hhu
    (fun i ↦ (hShift i).trans hu₁'') (fun i j hij ↦ (hRel i j hij).trans hu₁'')
  have hPert : 8*K^4*u≤1/2 := by
    have h := (le_div_iff₀ (show 0<16*K^4 by positivity)).mp (min_le_left (1/(16*K^4)) (min (1/8) (u₁/8)))
    change u*(16*K^4)≤1 at h
    nlinarith only [h]
  let Fsite i := (ginibreRingBlockRows Q₀ i)ᴴ*ginibreRingBlockRows Q₀ i
  have hSiteEq (i : J[l]) : Fsite i=ginibreFrameSiteMass (ginibreFramePhysicalPrefix x) i := by
    simp [Fsite,Q₀,ginibreFrameSiteMass]
  have hCov (i : J[l]) := crossoverCenterPhysical_ordinary_covariance_le x hL hK₀.le hu.le
    hFrame hStep hu₈ hPert i
  have hSite (i : J[l]) : ‖Fsite i‖≤K₁ := by
    rw [hSiteEq]
    exact (hCov i).1.trans ((by nlinarith only [sq_nonneg K] : K^2≤2*K^2).trans (le_max_right _ _))
  have hAvg (i : J[l]) : IsUnit (∑ j,ginibreRingOrdinaryWeight i j • Fsite j : M[k]).det := by
    simp_rw [hSiteEq]
    exact (hCov i).2.1
  have hAvgInv (i : J[l]) : ‖(∑ j,ginibreRingOrdinaryWeight i j • Fsite j : M[k])⁻¹‖≤K₁ := by
    simp_rw [hSiteEq]
    exact (hCov i).2.2.trans (le_max_right _ _)
  have hBlock i : ‖ginibreRingBlockRows Q₀ i‖≤K₁ ∧ ‖(ginibreRingBlockRows Q₀ i)⁻¹‖≤K₁ := by
    simp only [Q₀,ginibreRingBlockRows_amplitudeFrame,Matrix.l2_opNorm_conjTranspose,
      ← Matrix.conjTranspose_nonsing_inv]
    exact ⟨(hFrame i).1.trans (le_max_left _ _),(hFrame i).2.trans (le_max_left _ _)⟩
  have hFrame₁ i : ‖ginibreRingBlockRows Q₀ i ⊗ₖ (1:M[k])‖≤K₁ :=
    (l2_norm_ginibreKronecker_one_le _).trans (hBlock i).1
  have hFrame₂ i : ‖(ginibreRingBlockRows Q₀ i ⊗ₖ (1:M[k]))⁻¹‖≤K₁ := by
    rw [Matrix.inv_kronecker,inv_one]
    exact (l2_norm_ginibreKronecker_one_le _).trans (hBlock i).2
  have hFrob (D T : M[k]) (hD : ‖D‖≤K) (hT : ‖T‖≤K) :
      ginibreComplexFrobeniusSq (B₀ D T)≤F₀ := by
    have hB := ginibreComplexFrobeniusSq_crossoverPhysicalSpatialBorder_le_on_regular_chart
      x y G₀ T D 0 hW hK₁₀ hAsp hInv
      (fun _ ↦ by simpa only [Pi.zero_apply,zero_smul,sub_zero] using hD.trans (le_max_left _ _))
      (fun _ ↦ by simpa only [Pi.zero_apply,zero_smul,sub_zero] using hT.trans (le_max_left _ _))
      hSite hAvg hAvgInv hFrame₁ hFrame₂
    exact hB
  have hUnit i : IsUnit (ginibreRingBlockRows Q₀ i).det := by
    simp only [Q₀,ginibreRingBlockRows_amplitudeFrame,Matrix.det_conjTranspose]
    exact (ginibreFramePhysicalPrefix_isUnit_det x i).star
  have hZ (D T : M[k]) : Z D T=Z₀ D T := by
    unfold Z Z₀ Q crossoverCenterLiftedSourceResidual
    exact ginibreRingSpatialResidualBySite_mul_cutAmplitudeTransfer_smul_frame Q₀ T D 0 σ
      (ginibreRingFrameNormalScale_ne_zero l) hAvg
      (fun i ↦ (ginibreKronecker_one_det_inv (ginibreRingBlockRows Q₀ i) (hUnit i)).1)
  have hσ : 0≤σ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hE : 0≤σ*E := by unfold E; positivity
  have hEntries (D T : M[k]) (hD : ‖D‖≤1) (hT : ‖T‖≤1) i j :
      ‖(crossoverPhysicalGaugedResidual y (Z D T)) i j‖≤σ*E := by
    rw [hZ D T]
    simpa only [Z₀,crossoverCenterLiftedSourceResidual,ginibreRingSpatialResidualBySite_zero] using
      norm_ginibrePhysicalPinned_gaugedResidual_entries_le Q₀ T D σ hσ y hK₁
        (hT.trans hK₁) (hD.trans hK₁) hBlock hAvgInv i j
  have hTraceUnit (D T : M[k]) (hD : ‖D‖≤1) (hT : ‖T‖≤1) :
      ‖(G₀⁻¹*crossoverPhysicalGaugedResidual y (Z D T)).trace‖≤A₀ := by
    have h := (norm_trace_mul_le_crossover_linftyNorm G₀⁻¹ _ hE (hEntries D T hD hT)).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (crossover_linftyNorm_le_of_row_sums G₀⁻¹ hC.le hRow) (by positivity)) hE)
    refine h.trans ?_
    have hScale : (l+1:ℝ)*σ≤Real.sqrt A :=
      (crossover_microscopic_scale (by positivity) hW).trans_le (Real.sqrt_le_sqrt hAsp)
    have hCard : (Fintype.card ((J[l]×P[k])⊕(J[l]×P[k])):ℝ)=2*(Fintype.card P[k]:ℝ)*(l+1:ℝ) := by
      simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
      ring
    rw [hCard]
    change 2*(Fintype.card P[k]:ℝ)*(l+1:ℝ)*C*(σ*E)≤A₀
    calc
      _=(2*(Fintype.card P[k]:ℝ)*C*E)*((l+1:ℝ)*σ) := by ring
      _≤_ := mul_le_mul_of_nonneg_left hScale (by unfold E; positivity)
  have hTrace' (D T : M[k]) :
      ‖(G₀⁻¹*crossoverPhysicalGaugedResidual y (Z D T)).trace‖≤A₀*max ‖D‖ ‖T‖ :=
    norm_crossoverBulkGaugedSourceTrace_le y G₀ Q σ hTraceUnit D T
  let C₀ := A₀*K
  have hTrace (D T : M[k]) (hD : ‖D‖≤K) (hT : ‖T‖≤K) : (B₀ D T).trace.re≤C₀ := by
    unfold B₀
    rw [trace_crossoverPhysicalGaugedBorderNormalized,Complex.add_re,Complex.neg_re,Complex.natCast_re]
    exact (add_le_of_nonpos_left (neg_nonpos.mpr (Nat.cast_nonneg _))).trans
      ((Complex.re_le_norm _).trans ((hTrace' D T).trans
        (mul_le_mul_of_nonneg_left (max_le hD hT) hA₀)))
  let r := 1-‖a‖^2
  let s : ℂ := Real.sqrt ((3/2)*r)
  have hr : 0<r := hδ.trans_le ha
  have hs : s≠0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have hFrameUnit := crossoverPhysicalBalancedFrame_det_isUnit _ (ginibreFramePhysicalPrefix_isUnit_det x) y hs
  have hDet (D T : M[k]) : crossoverBulkPhysicalBorderDeterminant a z x y S W D T=
      (((2/3:ℂ)*(r:ℂ))^Fintype.card P[k])*(1+B₀ D T).det := by
    change (1+crossoverPhysicalCalibratedPerturbation x y G₀
      (ginibreRingResidualBySite Q ((σ:ℂ) • T) D σ*ginibreRingCutAmplitudeTransfer Q) (r:ℂ) s).det=_
    unfold B₀ Z crossoverCenterLiftedSourceResidual crossoverPhysicalCalibratedPerturbation
    rw [ginibreRingSpatialResidualBySite_zero]
    exact det_one_add_crossoverCalibratedBorder _ _ hs _ hFrameUnit _ _ _
  have hr₁ : r≤1 := sub_le_self _ (sq_nonneg _)
  have hConst : ‖(((2/3:ℂ)*(r:ℂ))^Fintype.card P[k])‖≤1 := by
    rw [norm_pow,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le]
    apply pow_le_one₀ (by positivity)
    calc
      _ ≤ ‖(2/3:ℂ)‖*1 := mul_le_mul_of_nonneg_left hr₁ (norm_nonneg _)
      _ ≤ 1 := by norm_num [norm_div]
  constructor
  · rw [hDet,norm_mul]
    exact ((mul_le_of_le_one_left (norm_nonneg _) hConst).trans
      ((norm_det_one_add_le_exp_ginibreTraceFrobenius (B₀ D T)).trans
        (Real.exp_le_exp.mpr (by linarith only [hTrace D T hD hT,hFrob D T hD hT])))).trans
      (le_add_of_nonneg_right (le_max_left _ _))
  intro D' T' hD' hT' hd
  let t := max ‖D'-D‖ ‖T'-T‖
  have ht : 0≤t := (norm_nonneg _).trans (le_max_left _ _)
  have hz : Z D' T'-Z D T=Z (D'-D) (T'-T) :=
    (crossoverCenterLiftedSourceResidual_sub Q D' D T' T σ).symm
  have hTraceDiff : ‖(B₀ D' T').trace-(B₀ D T).trace‖≤A₀*t := by
    simp only [B₀,trace_crossoverPhysicalGaugedBorderNormalized,add_sub_add_left_eq_sub,
      ← Matrix.trace_sub,← Matrix.mul_sub,crossoverPhysicalGaugedResidual_sub,hz]
    exact hTrace' _ _
  have ht₁ : A₀*t≤1 := by
    calc
      A₀*t ≤ (A₀+1)*t := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ht
      _ ≤ (A₀+1)*(A₀+1)⁻¹ := mul_le_mul_of_nonneg_left hd (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  have hFrobDiff : ginibreComplexFrobeniusSq (Z D' T'-Z D T)≤H*t^2 := by
    rw [hz]
    refine (ginibreComplexFrobeniusSq_crossoverCenterLiftedSourceResidual_le_source_norm
      x (D'-D) (T'-T) hW hK₁ hSite hAvg hAvgInv hFrame₁ hFrame₂).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAsp (sq_nonneg _)) (sq_nonneg _)
  have hAspect₀ : 0≤A := (div_nonneg (by positivity) hW.le).trans hAsp
  have hSize : ‖G₀⁻¹‖^2*(2*ginibreComplexFrobeniusSq (Z D' T'-Z D T))≤(L*t)^2 := by
    calc
      _ ≤ C^2*(2*(H*t^2)) := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hInv 2)
        (mul_le_mul_of_nonneg_left hFrobDiff (by norm_num))
        (mul_nonneg (by norm_num) (ginibreComplexFrobeniusSq_nonneg _)) (sq_nonneg _)
      _ = _ := by
        rw [mul_pow,show L^2=C^2*(2*H) from Real.sq_sqrt (by unfold H; positivity)]
        ring
  have hDiff := norm_det_crossoverPhysicalGaugedBorderNormalized_sub_le x y G₀ (Z D T) (Z D' T')
    (hFrob D T hD hT) (hFrob D' T' hD' hT') (hTrace D T hD hT) (hTrace D' T' hD' hT')
    hTraceDiff ht₁ hSize (mul_nonneg (Real.sqrt_nonneg _) ht)
  rw [hDet,hDet,← mul_sub,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) hConst).trans (hDiff.trans ?_)
  calc
    _ = B₁*t := by unfold B₁; ring
    _ ≤ B*t := mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_add_of_nonneg_left (Real.exp_nonneg _))) ht

set_option maxHeartbeats 8500000 in
theorem exists_norm_crossoverBulkPhysicalBorderDeterminant_le_on_regularChart
    (k : ℕ) {δ K A : ℝ} (hδ : 0<δ) (hK : 1≤K) :
    ∃ u B : ℝ,0<u ∧ 0<B ∧ ∀ {l : ℕ},3≤l+1 →
      ∀ (a : ℂ),δ≤1-‖a‖^2 → ∀ (z : F[k]→ℂ)
      (x : X[k,l]) (y : J[l]→G[k]) (S : J[l]→M[k]) (D T : M[k]) {W : ℝ},
      0<W → (l+1:ℝ)/W≤A → ‖D‖≤K → ‖T‖≤K →
      (∀ i,‖ginibreFramePhysicalPrefix x i‖≤K ∧ ‖(ginibreFramePhysicalPrefix x i)⁻¹‖≤K) →
      (∀ i,ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i)≤u) →
      (∀ i,‖S i-ginibreRingRadialShift z y i-((1-‖a‖^2:ℝ):ℂ) • (1:M[k])‖≤u) →
      (∀ i j,cyclicBlockDistance i j≤1 → ‖ginibreRingRelativeUnitary y i j-1‖≤u) →
        ‖crossoverBulkPhysicalBorderDeterminant a z x y S W D T‖≤B := by
  obtain ⟨u,B,d,hu,hB,hd,h⟩ := exists_crossoverBulkPhysicalBorderDeterminant_source_bounds_on_regularChart
    k (K:=K) (A:=A) hδ hK
  refine ⟨u,B,hu,hB,?_⟩
  intro l hL a ha z x y S D T W hW hAsp hD hT hFrame hStep hShift hRel
  exact (h hL a ha z x y S D T hW hAsp hD hT hFrame hStep hShift hRel).1

end NHBandPoisson
