module

public import NHBandPoisson.GinibreFramePartitionComparison
public import NHBandPoisson.GinibreFrameTrueTangentMeasure

/-! The exact positive tangent measure and its retained frame chart
have the same limiting mass under wide band scaling. -/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace NHBandPoisson

set_option maxHeartbeats 6000000 in
theorem exists_ginibreFrameTrueTangentMeasure_clippingBox_error_le
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ) :
    ∃ ε₀>0,∀ {ε : ℝ},0<ε → ε≤ε₀ →
      ∃ C>0,∀ {l W : ℕ},3≤l+1 → 0<W → (l+1:ℝ)/W≤1 →
      ∀ {q : ℝ},0≤q → q≤1-δ →
        |(ginibreFrameTrueTangentMeasure k l W q).real
          (ginibreFrameClippingBox (k:=k) (n:=l) ε)-1|≤C*((l+1:ℝ)/W) := by
  obtain ⟨e,A,he,hA,hMean⟩ := exists_ginibreFrameSmoothClosedLikelihood_mean_error_le hδ hδ' k
  obtain ⟨d,hd,hOff⟩ := exists_integral_ginibreFrameSmoothLikelihood_offBox_le hδ hδ' k
  refine ⟨min e d,lt_min he hd,?_⟩
  intro ε hε hCut
  obtain ⟨B,hB,hTail⟩ := hOff hε (hCut.trans (min_le_right _ _)) 1
  refine ⟨A+B,add_pos hA hB,?_⟩
  intro l W hL hW hSmall q hq hBulk
  have hW' : 0<(W:ℝ) := Nat.cast_pos.mpr hW
  let p : GinibreFrameBulkParameters δ := ⟨l,q,W,hq,hBulk,hW',hSmall⟩
  let X := GinibreHermitianComponent (k+1)→RingIncrements (l+1)
  let μ := ginibrePositiveFrameTangentGaussian (k+1) l q W
  let V := ginibreFrameClippingBox (k:=k) (n:=l) ε
  let Y := ginibreFrameSmoothClosedLikelihood (k:=k) (n:=l) ε q W
  let F (x : X) := ginibreFrameClosedLikelihood W q (ginibreFrameTangentFreeCoordinates x)
  have hV : MeasurableSet V := measurableSet_ginibreFrameClippingBox _
  have hY (x : X) : 0≤Y x := (ginibreFrameSmoothClosedLikelihood_pos _ _ _ x).le
  obtain ⟨hI,hM⟩ := hMean hL hq hBulk hW' hε (hCut.trans (min_le_left _ _)) hSmall
  have hS : (∫ x in Vᶜ,Y x ∂μ)≤B*((l+1:ℝ)/W) := by
    simpa only [pow_one,p,GinibreFrameBulkParameters.tangentLaw] using hTail p hL
  have hVsum : (∫ x in V,Y x ∂μ)+(∫ x in Vᶜ,Y x ∂μ)=∫ x,Y x ∂μ :=
    integral_add_compl hV hI
  have hS₀ : 0≤∫ x in Vᶜ,Y x ∂μ := integral_nonneg hY
  have hEq : (ginibreFrameTrueTangentMeasure k l W q).real V=∫ x in V,Y x ∂μ := by
    have hInt : (∫⁻ x in V,F x ∂μ)=ENNReal.ofReal (∫ x in V,Y x ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hI.integrableOn (ae_of_all _ hY)]
      apply setLIntegral_congr_fun hV
      intro x hx
      exact ginibreFrameClosedLikelihood_eq_smooth_of_box W x hx
    change ((μ.withDensity F) V).toReal=_
    rw [withDensity_apply _ hV,hInt,ENNReal.toReal_ofReal (integral_nonneg hY)]
  rw [hEq,abs_le]
  have hM' := abs_le.mp hM
  constructor <;> linarith only [hM'.1,hM'.2,hVsum,hS,hS₀,
    mul_nonneg hB.le (show 0≤(l+1:ℝ)/W by positivity)]

set_option maxHeartbeats 6100000 in
theorem exists_ginibreFrameTrueTangentMeasure_univ_error_le
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ) :
    ∃ (W₀ : ℕ) (η C : ℝ),0<η ∧ 0<C ∧
      ∀ {l W : ℕ},3≤l+1 → W₀≤W → 0<W → (l+1:ℝ)/W≤η →
      ∀ {q : ℝ},0≤q → q≤1-δ →
      let m := ginibreFrameTrueTangentMeasure k l W q univ
      m≠⊤ ∧ |m.toReal-1|≤C*((l+1:ℝ)/W) := by
  obtain ⟨W₀,η,hη,C,hC,H⟩ := exists_ginibrePositiveFramePartition_relative_error_le hδ hδ' k
  refine ⟨W₀,η,C,hη,hC,?_⟩
  intro l W hL hW₀ hW hSmall q hq hBulk m
  let Z := ginibreFrameTangentFreePartition (k+1) l q W
  let P := ginibrePositiveFramePartition (k:=k+1) (n:=l) W q
  obtain ⟨hP,hRel⟩ := H l W hL hW₀ hSmall hq hBulk
  obtain ⟨hZ,hZTop,_⟩ := ginibreFrameTangentFreeDensity (k:=k+1) (n:=l)
    hq hδ hδ' hBulk (Nat.cast_pos.mpr hW)
  have hEq : P=Z*m := by
    unfold m ginibreFrameTrueTangentMeasure
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact ginibrePositiveFramePartition_eq_tangentPartition_mul_closedLikelihood W hq hδ hδ' hBulk hW
  have hTop : m≠⊤ := by
    intro hm
    change P≠⊤ at hP
    rw [hEq,hm,ENNReal.mul_top hZ] at hP
    exact hP rfl
  have hMass : P.toReal/Z.toReal=m.toReal := by
    rw [hEq,ENNReal.toReal_mul,mul_div_cancel_left₀ _ (ENNReal.toReal_pos hZ hZTop).ne']
  change |P.toReal/Z.toReal-1|≤_ at hRel
  exact ⟨hTop,hMass ▸ hRel⟩

set_option maxHeartbeats 6500000 in
theorem exists_tendsto_ginibreFrameNormalizedTrueTangentMeasure_clippingBox_mass
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ) :
    ∃ ε₀>0,∀ {ε : ℝ},0<ε → ε≤ε₀ →
      ∀ (l W : ℕ→ℕ) (q : ℕ→ℝ),
        (∀ᶠ n in atTop,3≤l n+1 ∧ 0≤q n ∧ q n≤1-δ) →
        Tendsto W atTop atTop →
        Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 0) →
        Tendsto (fun n ↦ (ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) (q n)).real
          (ginibreFrameClippingBox (k:=k) (n:=l n) ε)) atTop (𝓝 1) := by
  obtain ⟨ε₀,hε₀,H⟩ := exists_ginibreFrameTrueTangentMeasure_clippingBox_error_le hδ hδ' k
  obtain ⟨W₀,η,B,hη,_,HT⟩ := exists_ginibreFrameTrueTangentMeasure_univ_error_le hδ hδ' k
  refine ⟨ε₀,hε₀,?_⟩
  intro ε hε hCut l W q hBulk hW hRatio
  obtain ⟨A,_,HC⟩ := H hε hCut
  let μ (n : ℕ) := ginibreFrameTrueTangentMeasure k (l n) (W n) (q n)
  let V (n : ℕ) := ginibreFrameClippingBox (k:=k) (n:=l n) ε
  have hWidth : ∀ᶠ n in atTop,max 1 W₀≤W n := (tendsto_atTop.1 hW) _
  have hSmall : ∀ᶠ n in atTop,(l n+1:ℝ)/W n≤min 1 η :=
    (hRatio.eventually (gt_mem_nhds (lt_min zero_lt_one hη))).mono (fun _ h ↦ h.le)
  have hFull : ∀ᶠ n in atTop,(μ n) univ≠⊤ ∧ |(μ n).real univ-1|≤B*((l n+1:ℝ)/W n) := by
    filter_upwards [hBulk,hWidth,hSmall] with n hn hw hs
    exact HT hn.1 ((le_max_right _ _).trans hw) ((le_max_left _ _).trans hw)
      (hs.trans (min_le_right _ _)) hn.2.1 hn.2.2
  have hClip : ∀ᶠ n in atTop,|(μ n).real (V n)-1|≤A*((l n+1:ℝ)/W n) := by
    filter_upwards [hBulk,hWidth,hSmall] with n hn hw hs
    exact HC hn.1 ((le_max_left _ _).trans hw) (hs.trans (min_le_left _ _)) hn.2.1 hn.2.2
  have hT : Tendsto (fun n ↦ (μ n).real univ) atTop (𝓝 1) := by
    have hB : Tendsto (fun n ↦ B*((l n+1:ℝ)/W n)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hRatio.const_mul B
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB
      (Eventually.of_forall fun _ ↦ dist_nonneg)
      (hFull.mono fun n hn ↦ by simpa only [Real.dist_eq] using hn.2)
  have hC : Tendsto (fun n ↦ (μ n).real (V n)) atTop (𝓝 1) := by
    have hA : Tendsto (fun n ↦ A*((l n+1:ℝ)/W n)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hRatio.const_mul A
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hA
      (Eventually.of_forall fun _ ↦ dist_nonneg)
      (hClip.mono fun n hn ↦ by simpa only [Real.dist_eq] using hn)
  have hD := hC.div hT (by norm_num : (1:ℝ)≠0)
  rw [div_one] at hD
  refine hD.congr (fun n ↦ ?_)
  change (μ n).real (V n)/(μ n).real univ=(((μ n) univ)⁻¹ • (μ n)).real (V n)
  simp only [measureReal_def,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_inv,div_eq_mul_inv]
  exact mul_comm _ _

end NHBandPoisson
