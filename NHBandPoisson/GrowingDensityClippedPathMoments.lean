module

public import NHBandPoisson.GrowingDensityClippedLocalScore

/-! The clipped moments for the normalized homogeneous open-path Gibbs measure,
with quantitative errors from a good increment box and the prefactor score. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

def growingDensityNormalizedGibbsMeasure {n : ℕ} (W : ℝ)
    (V L : (Fin (n+1)→ℝ)→ℝ) : Measure (Fin (n+1)→ℝ) :=
  let ν := growingDensityGibbsMeasure W V L
  (ν univ)⁻¹ • ν

theorem isProbabilityMeasure_growingDensityNormalizedGibbsMeasure {n : ℕ}
    (W : ℝ) (V L : (Fin (n+1)→ℝ)→ℝ)
    (hV : Measurable V) (hL : Measurable L)
    (hMass : Integrable (fun x ↦ Real.exp (L x-W*V x))) :
    IsProbabilityMeasure (growingDensityNormalizedGibbsMeasure W V L) := by
  let f (x : Fin (n+1)→ℝ) := Real.exp (L x-W*V x)
  let ν := growingDensityGibbsMeasure W V L
  have hf : Measurable (fun x ↦ ENNReal.ofReal (f x)) :=
    (Real.continuous_exp.measurable.comp (hL.sub (hV.const_mul W))).ennreal_ofReal
  have hν : ν univ=∫⁻ x, ENNReal.ofReal (f x) := by
    simp only [ν,growingDensityGibbsMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,f]
  have hs : Function.support (fun x ↦ ENNReal.ofReal (f x))=univ := by
    ext x
    simp only [Function.mem_support,mem_univ,iff_true]
    exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have h0 : ν univ≠0 := by
    rw [hν,← pos_iff_ne_zero,lintegral_pos_iff_support hf,hs]
    exact pos_iff_ne_zero.mpr (Measure.measure_univ_ne_zero.mpr (NeZero.ne volume))
  have ht : ν univ≠∞ := by
    rw [hν]
    exact ((lintegral_ofReal_le_lintegral_enorm f).trans_lt hMass.hasFiniteIntegral).ne
  refine ⟨?_⟩
  change ((ν univ)⁻¹ • ν) univ=1
  rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel h0 ht]

private theorem pathOffset_dist_triangle (i j k : ℤ) :
    (i-k).natAbs≤(i-j).natAbs+(j-k).natAbs := by
  simpa only [sub_add_sub_cancel] using Int.natAbs_add_le (i-j) (j-k)

set_option maxHeartbeats 1600000 in
/-- Step 5 on a finite homogeneous path. The larger window yields the
scaled second moments needed on the three-point stencil in the smaller
window. The probability of the complement and the two local bounds on the
prefactor score are the inputs from the preceding steps. -/
theorem exists_growingDensityClippedPath_moment_errors :
    ∃ C ≥ (0:ℝ), ∀ {n : ℕ} {q δ W η A B σ M : ℝ}
      (hq : 0≤q) (hδ : 0<δ) (hδ₁ : δ≤1) (hqδ : q≤1-δ)
      (hW : 0≤W) (hη : 0≤η) (hη₁ : η<1)
      (hA : 0≤A) (hB : 0≤B) (hσ : 0≤σ) (hM : 0≤M)
      (pin i : ℤ) (mCov mMean : ℕ)
      (L : (Fin (n+1)→ℝ)→ℝ) (hMeasL : Measurable L)
      (hDiffL : ∀ j, let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) j
        ∀ y : Fin n→ℝ, ∀ t : ℝ, DifferentiableAt ℝ (fun u ↦ L (e.symm (u,y))) t)
      (hMeasP : ∀ j, Measurable (growingDensityPartialDeriv j L))
      (hMass : Integrable (fun x ↦ Real.exp (L x-W*openPathPotential (fun _ ↦ q) x)))
      (hPref : ∀ j x, |growingDensityPartialDeriv j L x|≤A)
      (b : ℤ→ℝ) (hb : ∀ j, |b j|≤M)
      (good : Set (Fin (n+1)→ℝ)) (hGood : MeasurableSet good)
      (hInterior : ∀ j, (i-j).natAbs<mMean+mCov+1 →
        ∃ a : Fin (n+1), growingDensityPathOffset pin a=j ∧ 0<a.val ∧ a.val+1<n+1)
      (hSmall : ∀ a : Fin (n+1), (i-growingDensityPathOffset pin a).natAbs≤mMean+mCov+1 →
        ∀ x∈good, |x a|≤η)
      (hPrefGood : ∀ a : Fin (n+1), (i-growingDensityPathOffset pin a).natAbs<mMean+mCov+1 →
        ∀ x∈good, |growingDensityPartialDeriv a L x|≤B)
      (hPrefMean : ∀ a : Fin (n+1), (i-growingDensityPathOffset pin a).natAbs<mMean →
        ∀ x∈good, |growingDensityPartialDeriv a L x-b (growingDensityPathOffset pin a)|≤σ),
      let μ := growingDensityNormalizedGibbsMeasure W (openPathPotential (fun _ ↦ q)) L
      let Y := growingDensityClippedPath (n:=n+1) pin
      let εCov := (72/δ^2) * (W*C*η^3+B*η+(W*6*2+1+2*A)*μ.real goodᶜ+
        (1+(2/3)*W*(2:ℝ)^2)*(1-δ/2)^mCov)
      (∀ u v, (i-u).natAbs≤mMean → (i-v).natAbs≤mMean →
        |growingDensityClippedSecondMoment μ W Y u v-growingDensityHessianGreen q (u-v)|≤εCov) ∧
      |growingDensityClippedMean μ W Y i-(∑' j,growingDensityHessianGreen q (i-j)*b j)| ≤
        (72/δ^2)*(W*C*η^3+σ+(W*6+(A+M))*μ.real goodᶜ+εCov/9+
          ((2/3)*W*2+M)*(1-δ/2)^mMean) := by
  obtain ⟨C,hC,hScore⟩ := exists_growingDensityClippedPath_score_errors
  refine ⟨C,hC,?_⟩
  intro n q δ W η A B σ M hq hδ hδ₁ hqδ hW hη hη₁ hA hB hσ hM pin i mCov mMean
    L hMeasL hDiffL hMeasP hMass hPref b hb good hGood hInterior hSmall
    hPrefGood hPrefMean μ Y εCov
  let Z := (growingDensityGibbsMeasure W (openPathPotential (fun _ ↦ q)) L univ)⁻¹
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_growingDensityNormalizedGibbsMeasure
    W _ _ (measurable_openPathPotential _) hMeasL hMass
  let S := growingDensityExtendPath (n:=n+1) pin (fun a x ↦ openPathEdgeScore (fun _ ↦ q) x a)
  let P := growingDensityExtendPath pin (fun a ↦ growingDensityPartialDeriv a L)
  have hq₁ : q≤1 := by linarith
  have hQ (_ : Fin (n+2)) : 0≤q ∧ q≤1 := ⟨hq,hq₁⟩
  have hYm (j : ℤ) : Measurable (Y j) := measurable_growingDensityClippedPath pin j
  have hY (j : ℤ) (x : Fin (n+1)→ℝ) : |Y j x|≤2 := abs_growingDensityClippedPath_le pin j x
  have hSm (j : ℤ) : Measurable (S j) :=
    measurable_growingDensityExtendPath _ _ (measurable_openPathEdgeScore _) j
  have hPm (j : ℤ) : Measurable (P j) := measurable_growingDensityExtendPath _ _ hMeasP j
  have hLoc (a : Fin (n+1))
      (ha : (i-growingDensityPathOffset pin a).natAbs<mMean+mCov+1)
      (hl : 0<a.val) (hr : a.val+1<n+1) (x : Fin (n+1)→ℝ) (hx : x∈good) :
      let j := growingDensityPathOffset pin a
      |growingDensityHessian q (fun t ↦ Y t x) j-S j x|≤C*η^2 ∧
        |growingDensityHessian q (fun t ↦ Y t x) j+
          growingDensityQuadraticScore (fun t ↦ Y t x) j-S j x|≤C*η^3 := by
    intro j
    have hbox (d : Fin (n+1)) (hd : |(d.val:ℤ)-(a.val:ℤ)|≤1) : |x d|≤η := by
      have hnear : (j-growingDensityPathOffset pin d).natAbs≤1 := by
        have heq : j-growingDensityPathOffset pin d=-((d.val:ℤ)-(a.val:ℤ)) := by
          dsimp only [j,growingDensityPathOffset]
          ring
        rw [heq,Int.natAbs_neg]
        exact_mod_cast (Int.abs_eq_natAbs _ ▸ hd)
      have ht := pathOffset_dist_triangle i j (growingDensityPathOffset pin d)
      exact hSmall d (by change (i-j).natAbs<_ at ha; omega) x hx
    simpa only [S,growingDensityExtendPath_offset,j] using
      hScore q η pin x a hq hq₁ hη hη₁.le hl hr hbox
  have hGlob (a : Fin (n+1)) (x : Fin (n+1)→ℝ) :
      let j := growingDensityPathOffset pin a
      |growingDensityHessian q (fun t ↦ Y t x) j-S j x|≤6 ∧
        |growingDensityHessian q (fun t ↦ Y t x) j+
          growingDensityQuadraticScore (fun t ↦ Y t x) j-S j x|≤6 := by
    simpa only [S,growingDensityExtendPath_offset] using
      growingDensityClippedPath_score_errors_global hq hq₁ pin x a
  have hCov (u v : ℤ) (hu : (i-u).natAbs≤mMean) (hv : (i-v).natAbs≤mMean) :
      |growingDensityClippedSecondMoment μ W Y u v-growingDensityHessianGreen q (u-v)|≤εCov := by
    obtain ⟨d,hd,_,_⟩ := hInterior v (by omega)
    let J (x : Fin (n+1)→ℝ) := deriv (openPathSmoothClipCoordinate 1) (x d)
    have hJm : Measurable J := (contDiff_openPathSmoothClipCoordinate 1).continuous_deriv_one.measurable.comp
      (measurable_pi_apply _)
    have hYv (x : Fin (n+1)→ℝ) (hx : x∈good) : |Y v x|≤η := by
      rw [← hd]
      simp only [Y,growingDensityClippedPath,growingDensityExtendPath_offset]
      exact (abs_openPathSmoothClipCoordinate_le (by norm_num : (0:ℝ)<1) _).trans
        ((min_le_left _ _).trans (hSmall d (by rw [hd]; omega) x hx))
    have hJgood (x : Fin (n+1)→ℝ) (hx : x∈good) : J x=1 :=
      deriv_growingDensityClippedPath_eq_one ((hSmall d (by rw [hd]; omega) x hx).trans_lt hη₁)
    have hJ (x : Fin (n+1)→ℝ) : |J x-1|≤1 := abs_deriv_growingDensityClippedPath_sub_one_le _
    have hNear (j : ℤ) (hj : (u-j).natAbs<mCov) : (i-j).natAbs<mMean+mCov+1 :=
      (pathOffset_dist_triangle i u j).trans_lt (by omega)
    apply growingDensityClippedSecondMoment_le_error μ (K:=2) (U:=6) (D:=1)
      hq hδ hδ₁ hqδ hW hη hC (by norm_num) (by norm_num) hA hB (by norm_num)
      u v mCov Y S P J hYm hY hSm hPm hJm good hGood hYv hJgood hJ
    · intro j hj x
      obtain ⟨a,rfl,_,_⟩ := hInterior j (hNear j hj)
      exact (hGlob a x).1
    · intro j hj x hx
      obtain ⟨a,rfl,hl,hr⟩ := hInterior j (hNear j hj)
      exact (hLoc a (hNear _ hj) hl hr x hx).1
    · intro j hj x
      obtain ⟨a,rfl,_,_⟩ := hInterior j (hNear j hj)
      simpa only [P,growingDensityExtendPath_offset] using hPref a x
    · intro j hj x hx
      obtain ⟨a,rfl,_,_⟩ := hInterior j (hNear j hj)
      simpa only [P,growingDensityExtendPath_offset] using hPrefGood a (hNear _ hj) x hx
    · intro j hj
      obtain ⟨a,rfl,_,_⟩ := hInterior j (hNear j hj)
      rw [← hd]
      exact growingDensityOpenPath_integer_clipped_coordinate_ibp pin a d W _ hQ L
        (contDiff_openPathSmoothClipCoordinate 1) hMeasL (hDiffL _) (hMeasP _) hMass
        (B:=2) (C:=1) (fun t ↦ by
          have h := abs_openPathSmoothClipCoordinate_le (by norm_num : (0:ℝ)<1) t
          exact h.trans (min_le_right _ _ |>.trans_eq (by norm_num)))
        (abs_deriv_openPathSmoothClipCoordinate_le (by norm_num)) (hPref _) Z
  have hPow : 0≤1-δ/2 := by linarith
  have hTail : 0≤μ.real goodᶜ := measureReal_nonneg
  have hεCov : 0≤εCov := by
    dsimp only [εCov]
    positivity
  refine ⟨hCov,?_⟩
  apply growingDensityClippedMean_le_error μ (K:=2) (U:=6) (εCov:=εCov)
    hq hδ hδ₁ hqδ hW hη hC (by norm_num)
    (by norm_num) (add_nonneg hA hM) hσ hεCov hM
    i mMean Y S P b hb hYm hY hSm hPm good hGood
  · intro j hj x
    obtain ⟨a,rfl,_,_⟩ := hInterior j (by omega)
    exact (hGlob a x).2
  · intro j hj x hx
    obtain ⟨a,rfl,hl,hr⟩ := hInterior j (by omega)
    exact (hLoc a (by omega) hl hr x hx).2
  · intro j hj x
    obtain ⟨a,rfl,_,_⟩ := hInterior j (by omega)
    exact (abs_sub _ _).trans (add_le_add
      (by simpa only [P,growingDensityExtendPath_offset] using hPref a x) (hb _))
  · intro j hj x hx
    obtain ⟨a,rfl,_,_⟩ := hInterior j (by omega)
    simpa only [P,growingDensityExtendPath_offset] using hPrefMean a hj x hx
  · intro j hj u hu v hv
    have hnear (t : ℤ) (ht : t∈({j-1,j,j+1}:Set ℤ)) : (i-t).natAbs≤mMean := by
      simp only [mem_insert_iff,mem_singleton_iff] at ht
      have hdiff : (j-t).natAbs≤1 := by
        rcases ht with rfl | rfl | rfl <;> simp
      exact (pathOffset_dist_triangle i j t).trans (by omega)
    exact hCov u v (hnear u hu) (hnear v hv)
  · intro j hj
    obtain ⟨a,rfl,_,_⟩ := hInterior j (by omega)
    exact growingDensityOpenPath_integer_score_expectation pin a W _ hQ L
      hMeasL (hDiffL _) (hMeasP _) hMass (hPref _) Z

end NHBandPoisson
