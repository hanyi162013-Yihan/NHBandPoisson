module

public import NHBandPoisson.GinibreFrameClippedClosedDominance
public import NHBandPoisson.GinibreFrameJacobianTangentPowers
public import NHBandPoisson.GinibreFrameTangentFreeDensity

/-! The clipped closed likelihood has uniformly bounded positive moments
under the additive tangent bridge. -/

@[expose] public noncomputable section

open MeasureTheory

namespace NHBandPoisson

section

variable {k n : ℕ}
local notation "U" => (GinibreHermitianComponent (k+1) → RingIncrements (n+1))

def ginibreFrameClosedTangentField (x : U) : Fin (n+1) → HermitianMatrixCoordinates (k+1) :=
  ginibreFrameCloseCoordinates (ginibreFrameSuccessiveClosure n (k+1) (ginibreFrameTangentFreeCoordinates x)).1

theorem measurable_ginibreFrameClosedTangentField :
    Measurable (ginibreFrameClosedTangentField (k:=k) (n:=n)) :=
  measurable_ginibreFrameCloseCoordinates.comp
    ((measurable_ginibreFrameSuccessiveClosure n (k+1)).fst.comp measurable_ginibreFrameTangentFreeCoordinates)

def ginibreFrameScaledSmoothClosedLikelihood (s ε q W : ℝ) (x : U) : ℝ :=
  let Y := ginibreFrameClosedTangentField x
  let X := ginibrePositiveFrameTangentField x
  ginibreFrameDiagonalJacobian (ginibreFrameTangentFreeCoordinates x) *
    Real.exp (-W*(ginibrePositiveFrameQuadratic q Y + s*ginibreFrameFieldClippedRemainder ε q Y -
      ginibrePositiveFrameQuadratic q X))

theorem ginibreFrameScaledSmoothClosedLikelihood_pos (s ε q W : ℝ) (x : U) :
    0 < ginibreFrameScaledSmoothClosedLikelihood s ε q W x :=
  mul_pos (ginibreFrameDiagonalJacobian_pos _) (Real.exp_pos _)

def ginibreFrameSmoothClosedLikelihood (ε q W : ℝ) (x : U) : ℝ :=
  let Y := ginibreFrameClosedTangentField x
  let X := ginibrePositiveFrameTangentField x
  ginibreFrameDiagonalJacobian (ginibreFrameTangentFreeCoordinates x) *
    Real.exp (-W*(ginibrePositiveFrameQuadratic q Y + ginibreFrameFieldClippedRemainder ε q Y -
      ginibrePositiveFrameQuadratic q X))

theorem ginibreFrameSmoothClosedLikelihood_pos (ε q W : ℝ) (x : U) :
    0 < ginibreFrameSmoothClosedLikelihood ε q W x :=
  mul_pos (ginibreFrameDiagonalJacobian_pos _) (Real.exp_pos _)

theorem measurable_ginibreFrameScaledSmoothClosedLikelihood {ε q : ℝ} (s W : ℝ)
    (hF : ContDiff ℝ 1 (ginibreFrameCoordinateRemainder (k:=k) q ∘ ginibreEuclideanClip ε)) :
    Measurable (ginibreFrameScaledSmoothClosedLikelihood (k:=k) (n:=n) s ε q W) := by
  let Y := ginibreFrameClosedTangentField (k:=k) (n:=n)
  let X := ginibrePositiveFrameTangentField (k:=k+1) (n:=n)
  have hY : Measurable Y := measurable_ginibreFrameClosedTangentField
  have hX : Measurable X := by
    have he : ginibreFrameAdditiveCloseCoordinates ∘
        ginibreFrameTangentFreeCoordinates (k:=k+1) (n:=n) = X :=
      funext ginibreFrameAdditiveCloseCoordinates_tangent
    rw [← he]
    exact continuous_ginibreFrameAdditiveCloseCoordinates.measurable.comp measurable_ginibreFrameTangentFreeCoordinates
  have hQ := (continuous_ginibrePositiveFrameQuadratic (k:=k+1) (n:=n) q).measurable
  have hR : Measurable (ginibreFrameFieldClippedRemainder (k:=k) (n:=n) ε q) :=
    (contDiff_ginibreAdjacentSum (finRotate (n+1)) hF).continuous.measurable.comp
      measurable_ginibreFrameFieldCoordinates
  have hJ := measurable_ginibreFrameDiagonalJacobian.comp
    (measurable_ginibreFrameTangentFreeCoordinates (k:=k+1) (n:=n))
  exact hJ.mul (Real.continuous_exp.measurable.comp
    ((((hQ.comp hY).add ((hR.comp hY).const_mul s)).sub (hQ.comp hX)).const_mul (-W)))

theorem ginibreFrameScaledSmoothClosedLikelihood_one (ε q W : ℝ) (x : U) :
    ginibreFrameScaledSmoothClosedLikelihood 1 ε q W x =
      ginibreFrameSmoothClosedLikelihood ε q W x := by
  simp only [ginibreFrameScaledSmoothClosedLikelihood,ginibreFrameSmoothClosedLikelihood,one_mul]

theorem measurable_ginibreFrameSmoothClosedLikelihood {ε q : ℝ} (W : ℝ)
    (hF : ContDiff ℝ 1 (ginibreFrameCoordinateRemainder (k:=k) q ∘ ginibreEuclideanClip ε)) :
    Measurable (ginibreFrameSmoothClosedLikelihood (k:=k) (n:=n) ε q W) := by
  rw [← funext (ginibreFrameScaledSmoothClosedLikelihood_one (k:=k) (n:=n) ε q W)]
  exact measurable_ginibreFrameScaledSmoothClosedLikelihood 1 W hF

theorem ginibreFrameTangentClippedQuartic_double_le (ε : ℝ) (x : U) :
    ginibreFrameTangentClippedQuartic (2*ε) x ≤ 4*ginibreFrameTangentClippedQuartic ε x := by
  unfold ginibreFrameTangentClippedQuartic
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  let z := ginibreFrameTangentCoordinates x i
  change min (z^4) ((2*ε)^2*z^2) ≤ 4*min (z^4) (ε^2*z^2)
  rw [mul_min_of_nonneg _ _ (by norm_num)]
  exact min_le_min (by nlinarith [show 0≤z^4 by positivity]) (le_of_eq (by ring))

end

set_option maxHeartbeats 5000000 in
theorem exists_integral_pow_ginibreFrameScaledSmoothClosedLikelihood_le_of_ratio_le
    {δ H : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k p : ℕ) (scl : ℝ) :
    ∃ ε₀ C : ℝ, 0<ε₀ ∧ 0<C ∧
      ∀ {n : ℕ}, 3≤n+1 → ∀ {q W ε : ℝ}, 0≤q → q≤1-δ → 0<W → 0<ε → ε≤ε₀ →
        (n+1:ℝ)/W≤H →
        let μ := ginibrePositiveFrameTangentGaussian (k+1) n q W
        let Y := ginibreFrameScaledSmoothClosedLikelihood (k:=k) (n:=n) scl ε q W
        Integrable (fun x ↦ (Y x)^p) μ ∧ (∫ x, (Y x)^p ∂μ)≤C := by
  obtain ⟨a,D,ha,hD,hDom⟩ := exists_ginibreFrameClosedClippedAction_dominated_scaled hδ k scl
  obtain ⟨d,_,hd,_,hGrad⟩ := exists_ginibreFrameCoordinateClippedGradient (k:=k)
  obtain ⟨K,hK,hJ⟩ := exists_integral_pow_ginibreFrameJacobianTangent_le_of_ratio_le (H := H) hδ hδ' k (p*2)
  let B := 1+2*(p:ℝ)*(|scl|+4*D)
  have hB : 0≤B := by unfold B; positivity
  obtain ⟨b,A,hb,hA,hTilt⟩ := exists_integral_exp_ginibreFrameTangentCubicQuartic_bounds hδ hδ' k hB
  let M := A*(2*(p:ℝ)*|scl|+8*(p:ℝ)*D)
  let C := Real.sqrt K * Real.sqrt (Real.exp (M*H))
  have hC : 0<C := mul_pos (Real.sqrt_pos.2 hK) (Real.sqrt_pos.2 (Real.exp_pos _))
  refine ⟨min a (min d b),C,lt_min ha (lt_min hd hb),hC,?_⟩
  intro n hn q W ε hq hq' hW hε hCut hh μ Y
  let U := GinibreHermitianComponent (k+1) → RingIncrements (n+1)
  let J (x : U) := ginibreFrameDiagonalJacobian (ginibreFrameTangentFreeCoordinates x)
  let F := ginibreFrameTangentClippedRemainder (k:=k) (n:=n) ε q
  let G := ginibreFrameTangentClippedQuartic (k:=k+1) (n:=n) ε
  let s := -(p:ℝ)*scl
  let t := 4*(p:ℝ)*D
  let f (x : U) := (J x)^p
  let g (x : U) := Real.exp (s*W*F x+t*W*G x)
  have hs : |s|≤B := by
    unfold s B
    rw [abs_mul,abs_neg,abs_of_nonneg (Nat.cast_nonneg p)]
    nlinarith only [show 0≤(p:ℝ)*|scl| by positivity,show 0≤(p:ℝ)*D by positivity]
  have ht : 0≤t := by unfold t; positivity
  have hs₂ : |2*s|≤B := by
    unfold s B
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),abs_neg,
      abs_of_nonneg (Nat.cast_nonneg p)]
    nlinarith only [show 0≤(p:ℝ)*|scl| by positivity,show 0≤(p:ℝ)*D by positivity]
  have ht₂ : 2*t≤B := by unfold t B; nlinarith only [show 0≤(p:ℝ)*|scl| by positivity]
  have ht₁ : t≤B := by linarith only [ht,ht₂]
  have hCut' : ε≤b := hCut.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hA₁ := hTilt hn hq hq' hW hε hCut' hs ht ht₁
  have hA₂ := hTilt hn hq hq' hW hε hCut' hs₂ (show 0≤2*t by positivity) ht₂
  have hJp := hJ hq hq' hW hh
  have hfP (x : U) : (f x)^2=(J x)^(p*2) := by unfold f; rw [pow_mul]
  have hgP (x : U) : (g x)^2=Real.exp ((2*s)*W*F x+(2*t)*W*G x) := by
    unfold g
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  have hfM : Measurable f := (measurable_ginibreFrameDiagonalJacobian.comp
    (measurable_ginibreFrameTangentFreeCoordinates (k:=k+1) (n:=n))).pow_const p
  have hgI : Integrable g μ := hA₁.1
  have hf₂ : Integrable (fun x ↦ (f x)^2) μ := by simp_rw [hfP]; exact hJp.1
  have hg₂ : Integrable (fun x ↦ (g x)^2) μ := by simp_rw [hgP]; exact hA₂.1
  have hfLp : MemLp f 2 μ := (memLp_two_iff_integrable_sq hfM.aestronglyMeasurable).mpr hf₂
  have hgLp : MemLp g 2 μ := (memLp_two_iff_integrable_sq hgI.aestronglyMeasurable).mpr hg₂
  have hFG : Integrable (fun x ↦ f x*g x) μ := hfLp.integrable_mul hgLp
  have hf₀ (x : U) : 0≤f x := pow_nonneg (ginibreFrameDiagonalJacobian_pos _).le _
  have hg₀ (x : U) : 0≤g x := Real.exp_nonneg _
  have hMean : (∫ x, f x*g x ∂μ)≤C := by
    have h := integral_mul_norm_le_sqrt_integral_sq hfLp hgLp
    simp_rw [fun x ↦ Real.norm_of_nonneg (hf₀ x),fun x ↦ Real.norm_of_nonneg (hg₀ x),hfP,hgP] at h
    refine h.trans (mul_le_mul (Real.sqrt_le_sqrt hJp.2)
      (Real.sqrt_le_sqrt (hA₂.2.trans (Real.exp_le_exp.mpr ?_))) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have he : A*(|2*s|+2*t)*(n+1)/W = M*((n+1:ℝ)/W) := by
      unfold M t s
      rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),abs_neg,
      abs_of_nonneg (Nat.cast_nonneg p)]
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_left hh (by unfold M; positivity)
  have hy (x : U) : (Y x)^p≤f x*g x := by
    let X := ginibrePositiveFrameTangentField x
    let Z := ginibreFrameClosedTangentField x
    let z := ginibrePositiveFrameQuadratic q Z+scl*ginibreFrameFieldClippedRemainder ε q Z-
      ginibrePositiveFrameQuadratic q X
    have h := hDom hq hq' hε (hCut.trans (min_le_left _ _)) x
    change ginibrePositiveFrameQuadratic q X + scl*ginibreFrameFieldClippedRemainder ε q X -
      (ginibrePositiveFrameQuadratic q Z + scl*ginibreFrameFieldClippedRemainder ε q Z) ≤ _ at h
    rw [ginibreFrameFieldClippedRemainder_tangent] at h
    have h' := h.trans (mul_le_mul_of_nonneg_left (ginibreFrameTangentClippedQuartic_double_le ε x) hD.le)
    have hZ : -z≤-scl*F x+(4*D)*G x := by unfold z; linarith only [h']
    change (J x*Real.exp (-W*z))^p ≤ _
    rw [mul_pow,← Real.exp_nat_mul]
    apply mul_le_mul_of_nonneg_left _ (hf₀ x)
    unfold g
    apply Real.exp_le_exp.mpr
    refine (le_of_eq ?_).trans ((mul_le_mul_of_nonneg_left hZ (by positivity : 0≤(p:ℝ)*W)).trans_eq ?_)
    · ring
    · unfold s t; ring
  have hGrad' := hGrad hq (hq'.trans (sub_le_self 1 hδ.le)) hε
    (hCut.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hY : Measurable Y := measurable_ginibreFrameScaledSmoothClosedLikelihood scl W hGrad'.1
  have hYI : Integrable (fun x ↦ (Y x)^p) μ := hFG.mono' (hY.pow_const p).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (ginibreFrameScaledSmoothClosedLikelihood_pos _ _ _ _ x).le _)]
      exact hy x)
  exact ⟨hYI,(integral_mono hYI hFG hy).trans hMean⟩

theorem exists_integral_pow_ginibreFrameScaledSmoothClosedLikelihood_le
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k p : ℕ) (scl : ℝ) :
    ∃ ε₀ C : ℝ, 0<ε₀ ∧ 0<C ∧
      ∀ {n : ℕ}, 3≤n+1 → ∀ {q W ε : ℝ}, 0≤q → q≤1-δ → 0<W → 0<ε → ε≤ε₀ →
        (n+1:ℝ)/W≤1 →
        let μ := ginibrePositiveFrameTangentGaussian (k+1) n q W
        let Y := ginibreFrameScaledSmoothClosedLikelihood (k:=k) (n:=n) scl ε q W
        Integrable (fun x ↦ (Y x)^p) μ ∧ (∫ x, (Y x)^p ∂μ)≤C :=
  exists_integral_pow_ginibreFrameScaledSmoothClosedLikelihood_le_of_ratio_le (H := 1) hδ hδ' k p scl

theorem exists_integral_pow_ginibreFrameSmoothClosedLikelihood_le
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k p : ℕ) :
    ∃ ε₀ C : ℝ, 0<ε₀ ∧ 0<C ∧
      ∀ {n : ℕ}, 3≤n+1 → ∀ {q W ε : ℝ}, 0≤q → q≤1-δ → 0<W → 0<ε → ε≤ε₀ →
        (n+1:ℝ)/W≤1 →
        let μ := ginibrePositiveFrameTangentGaussian (k+1) n q W
        let Y := ginibreFrameSmoothClosedLikelihood (k:=k) (n:=n) ε q W
        Integrable (fun x ↦ (Y x)^p) μ ∧ (∫ x, (Y x)^p ∂μ)≤C := by
  simpa only [ginibreFrameScaledSmoothClosedLikelihood_one] using
    exists_integral_pow_ginibreFrameScaledSmoothClosedLikelihood_le hδ hδ' k p 1

end NHBandPoisson
