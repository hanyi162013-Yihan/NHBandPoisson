module

public import NHBandPoisson.GrowingDensityHessianLocalization
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Step 5 covariance synthesis. The clipped integration-by-parts equation
and a local score error give the covariance on a padded window. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

theorem growingDensity_abs_integral_le_good_bad {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Set Ω} (hs : MeasurableSet s)
    {f : Ω → ℝ} (hf : Integrable f μ) {a b : ℝ} (ha : 0≤a) (_hb : 0≤b)
    (hGood : ∀ x∈s, |f x|≤a) (hGlobal : ∀ x, |f x|≤b) :
    |∫ x,f x ∂μ|≤a+b*μ.real sᶜ := by
  let g := sᶜ.indicator (fun _ : Ω ↦ b)
  have hg : Integrable g μ := (integrable_const b).indicator hs.compl
  have hMono : ∀ x, ‖f x‖≤a+g x := by
    intro x
    rw [Real.norm_eq_abs]
    by_cases hx : x∈s
    · rw [show g x=0 from indicator_of_notMem (by simpa using hx) _ ,add_zero]
      exact hGood x hx
    · rw [show g x=b from indicator_of_mem hx _]
      exact (hGlobal x).trans (le_add_of_nonneg_left ha)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono hf.norm
    ((integrable_const a).add hg) hMono).trans_eq ?_)
  rw [integral_add' (integrable_const a) hg,integral_const,probReal_univ,one_smul]
  unfold g
  rw [integral_indicator hs.compl,integral_const,measureReal_restrict_apply MeasurableSet.univ,
    univ_inter,smul_eq_mul,mul_comm (μ.real sᶜ)]

theorem growingDensityHessian_integral_mul {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (q W : ℝ) (Y : ℤ → Ω → ℝ) (T : Ω → ℝ) (j : ℤ)
    (hY : ∀ a, Integrable (fun x ↦ Y a x*T x) μ) :
    growingDensityHessian q (fun a ↦ W*(∫ x,Y a x*T x ∂μ)) j =
      W*(∫ x,growingDensityHessian q (fun a ↦ Y a x) j*T x ∂μ) := by
  let a := 2*(2-q)/9
  let b := (1-2*q)/9
  let F (i : ℤ) (x : Ω) := Y i x*T x
  have hEq (x : Ω) : growingDensityHessian q (fun a ↦ Y a x) j*T x =
      (a*F j x+b*F (j-1) x)+b*F (j+1) x := by
    unfold growingDensityHessian a b F
    ring
  have h₀ : Integrable (fun x ↦ a*F j x) μ := (hY j).const_mul a
  have h₁ : Integrable (fun x ↦ b*F (j-1) x) μ := (hY (j-1)).const_mul b
  have h₂ : Integrable (fun x ↦ b*F (j+1) x) μ := (hY (j+1)).const_mul b
  simp_rw [hEq]
  rw [show (fun x ↦ (a*F j x+b*F (j-1) x)+b*F (j+1) x) =
    ((fun x ↦ a*F j x)+(fun x ↦ b*F (j-1) x))+(fun x ↦ b*F (j+1) x) from rfl]
  rw [integral_add' (h₀.add h₁) h₂,integral_add' h₀ h₁,
    integral_const_mul,integral_const_mul,integral_const_mul]
  change a*(W*∫ x,F j x ∂μ)+b*(W*∫ x,F (j-1) x ∂μ)+b*(W*∫ x,F (j+1) x ∂μ)=_
  ring

def growingDensityClippedSecondMoment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (W : ℝ) (Y : ℤ → Ω → ℝ) (j k : ℤ) : ℝ :=
  W*(∫ x,Y j x*Y k x ∂μ)

theorem growingDensity_integrable_of_abs_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    {B : ℝ} (hB : ∀ x, |f x|≤B) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ fun x ↦ by
    simpa only [Real.norm_eq_abs] using hB x)

theorem growingDensity_abs_integral_le_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ)
    {B : ℝ} (hB : ∀ x, |f x|≤B) : |∫ x,f x ∂μ|≤B := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono hf.norm
    (integrable_const B) (fun x ↦ by simpa only [Real.norm_eq_abs] using hB x)).trans_eq ?_)
  rw [integral_const,probReal_univ,one_smul]

theorem growingDensityHessian_abs_le_of_bounded {q L : ℝ} (hq : 0≤q) (hq₁ : q≤1)
    {Z : ℤ→ℝ} (hZ : ∀ j, |Z j|≤L) (hL : 0≤L) (j : ℤ) :
    |growingDensityHessian q Z j|≤(2/3)*L := by
  let a := 2*(2-q)/9
  let b := (1-2*q)/9
  have hRow : |a|+2*|b|≤2/3 := by
    have ha : 0≤a := by dsimp [a]; linarith
    have hb : |b|≤1/9 := abs_le.mpr ⟨by dsimp [b]; linarith,by dsimp [b]; linarith⟩
    rw [abs_of_nonneg ha]
    dsimp [a]
    linarith only [hq,hb]
  change |a*Z j+b*Z (j-1)+b*Z (j+1)|≤_
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  simp only [abs_mul]
  have h := mul_le_mul_of_nonneg_right hRow hL
  calc
    _ ≤ |a| * L+|b| * L+|b| * L := by
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hZ _) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (hZ _) (abs_nonneg _)))
        (mul_le_mul_of_nonneg_left (hZ _) (abs_nonneg _))
    _ ≤ _ := by linarith only [h]

set_option maxHeartbeats 950000 in
/-- Recover a column of the scaled clipped second moments from the exact
coordinate integration-by-parts identities on a padded window. -/
theorem growingDensityClippedSecondMoment_le_error
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {q δ W η C K U A B D : ℝ} (hq : 0≤q) (hδ : 0<δ) (hδ₁ : δ≤1) (hqδ : q≤1-δ)
    (hW : 0≤W) (hη : 0≤η) (hC : 0≤C) (hK : 0≤K) (hU : 0≤U) (hA : 0≤A)
    (hB : 0≤B) (hD : 0≤D) (i k : ℤ) (m : ℕ)
    (Y : ℤ → Ω → ℝ) (S P : ℤ → Ω → ℝ) (J : Ω → ℝ)
    (hYm : ∀ j, Measurable (Y j)) (hY : ∀ j x, |Y j x|≤K)
    (hSm : ∀ j, Measurable (S j)) (hPm : ∀ j, Measurable (P j)) (hJm : Measurable J)
    (good : Set Ω) (hGood : MeasurableSet good)
    (hYkGood : ∀ x∈good, |Y k x|≤η) (hJGood : ∀ x∈good, J x=1)
    (hJ : ∀ x, |J x-1|≤D)
    (hS : ∀ j, (i-j).natAbs<m → ∀ x,
      |growingDensityHessian q (fun a ↦ Y a x) j-S j x|≤U)
    (hSGood : ∀ j, (i-j).natAbs<m → ∀ x∈good,
      |growingDensityHessian q (fun a ↦ Y a x) j-S j x|≤C*η^2)
    (hP : ∀ j, (i-j).natAbs<m → ∀ x, |P j x|≤A)
    (hPGood : ∀ j, (i-j).natAbs<m → ∀ x∈good, |P j x|≤B)
    (hIBP : ∀ j, (i-j).natAbs<m →
      W*(∫ x,S j x*Y k x ∂μ) =
        (if j=k then ∫ x,J x ∂μ else 0) +(∫ x,Y k x*P j x ∂μ)) :
    let ε := W*C*η^3+B*η+(W*U*K+D+K*A)*μ.real goodᶜ
    let M := 1+(2/3)*W*K^2
    |growingDensityClippedSecondMoment μ W Y i k-growingDensityHessianGreen q (i-k)| ≤
      (72/δ^2)*(ε+M*(1-δ/2)^m) := by
  classical
  intro ε M
  let cov (j : ℤ) := growingDensityClippedSecondMoment μ W Y j k
  let unit (j : ℤ) : ℝ := if j=k then 1 else 0
  let H (j : ℤ) (x : Ω) := growingDensityHessian q (fun a ↦ Y a x) j
  have hq₁ : q≤1 := by linarith
  have hYmI (j : ℤ) : Integrable (fun x ↦ Y j x*Y k x) μ := by
    apply growingDensity_integrable_of_abs_bound μ ((hYm j).mul (hYm k)) (B:=K^2)
    intro x
    change |Y j x*Y k x|≤K^2
    rw [abs_mul,pow_two]
    exact mul_le_mul (hY j x) (hY k x) (abs_nonneg _) hK
  have hCov (j : ℤ) : |cov j|≤W*K^2 := by
    unfold cov growingDensityClippedSecondMoment
    rw [abs_mul,abs_of_nonneg hW]
    apply mul_le_mul_of_nonneg_left _ hW
    apply growingDensity_abs_integral_le_bound μ (hYmI j)
    intro x
    rw [abs_mul,pow_two]
    exact mul_le_mul (hY j x) (hY k x) (abs_nonneg _) hK
  have hUnit (j : ℤ) : |unit j|≤1 := by unfold unit; split_ifs <;> norm_num
  have hGlob (j : ℤ) : |growingDensityHessian q cov j-unit j|≤M := by
    refine (abs_sub _ _).trans ((add_le_add
      (growingDensityHessian_abs_le_of_bounded hq hq₁ hCov (by positivity) j) (hUnit j)).trans_eq ?_)
    dsimp only [M]
    ring
  have hLoc (j : ℤ) (hj : (i-j).natAbs<m) : |growingDensityHessian q cov j-unit j|≤ε := by
    let T (x : Ω) := W*((H j x-S j x)*Y k x)
    let V (x : Ω) := if j=k then J x-1 else 0
    let R (x : Ω) := Y k x*P j x
    have hHm : Measurable (H j) := by
      unfold H growingDensityHessian
      exact (((hYm j).const_mul _).add ((hYm (j-1)).const_mul _)).add ((hYm (j+1)).const_mul _)
    have hTm : Measurable T := (((hHm.sub (hSm j)).mul (hYm k))).const_mul W
    have hVm : Measurable V := by by_cases he : j=k <;> simp [V,he,hJm.sub_const]
    have hRm : Measurable R := (hYm k).mul (hPm j)
    have hT (x : Ω) : |T x|≤W*U*K := by
      simp only [T,abs_mul,abs_of_nonneg hW]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hS j hj x) (hY k x) (abs_nonneg _) hU) hW
    have hV (x : Ω) : |V x|≤D := by unfold V; split_ifs; exact hJ x; simpa using hD
    have hR (x : Ω) : |R x|≤K*A := by
      rw [show |R x|=|Y k x| * |P j x| by unfold R; rw [abs_mul]]
      exact mul_le_mul (hY k x) (hP j hj x) (abs_nonneg _) hK
    have hTI := growingDensity_integrable_of_abs_bound μ hTm hT
    have hVI := growingDensity_integrable_of_abs_bound μ hVm hV
    have hRI := growingDensity_integrable_of_abs_bound μ hRm hR
    have hHInt : Integrable (fun x ↦ H j x*Y k x) μ :=
      growingDensity_integrable_of_abs_bound μ (hHm.mul (hYm k)) (B:=(2/3)*K*K) (fun x ↦ by
        rw [abs_mul]
        exact mul_le_mul (growingDensityHessian_abs_le_of_bounded hq hq₁ (fun a ↦ hY a x) hK j)
          (hY k x) (abs_nonneg _) (by positivity))
    have hSInt : Integrable (fun x ↦ S j x*Y k x) μ := by
      apply growingDensity_integrable_of_abs_bound μ ((hSm j).mul (hYm k)) (B:=((2/3)*K+U)*K)
      intro x
      change |S j x*Y k x|≤((2/3)*K+U)*K
      rw [abs_mul]
      have hSb : |S j x|≤(2/3)*K+U := by
        rw [show S j x=H j x-(H j x-S j x) by ring]
        exact (abs_sub _ _).trans (add_le_add
          (growingDensityHessian_abs_le_of_bounded hq hq₁ (fun a ↦ hY a x) hK j) (hS j hj x))
      exact mul_le_mul hSb (hY k x) (abs_nonneg _) (by positivity)
    have hJInt : Integrable J μ := by
      apply growingDensity_integrable_of_abs_bound μ hJm (B:=D+1)
      intro x
      rw [show J x=(J x-1)+1 by ring]
      exact (abs_add_le _ _).trans (by simpa only [abs_one] using add_le_add (hJ x) (le_rfl (a:=(1:ℝ))))
    have hVInt : (∫ x,V x ∂μ)= (if j=k then ∫ x,J x ∂μ else 0)-unit j := by
      by_cases he : j=k
      · simp only [V,unit,ite_eq_left he,integral_sub hJInt (integrable_const _),
          integral_const,probReal_univ,one_smul]
      · simp [V,unit,he]
    have hTInt : (∫ x,T x ∂μ)=W*((∫ x,H j x*Y k x ∂μ)-(∫ x,S j x*Y k x ∂μ)) := by
      simp only [T,sub_mul,integral_const_mul,integral_sub hHInt hSInt]
    have hResid : growingDensityHessian q cov j-unit j=∫ x,T x+V x+R x ∂μ := by
      change _=∫ x,((T+V)+R) x ∂μ
      rw [integral_add' (hTI.add hVI) hRI,integral_add' hTI hVI,hTInt,hVInt]
      have hHess := growingDensityHessian_integral_mul μ q W Y (Y k) j hYmI
      change growingDensityHessian q cov j=W*(∫ x,H j x*Y k x ∂μ) at hHess
      rw [hHess,mul_sub,hIBP j hj]
      simp only [R]
      ring
    rw [hResid]
    apply (growingDensity_abs_integral_le_good_bad μ hGood
      ((hTI.add hVI).add hRI) (a:=W*C*η^3+B*η) (b:=W*U*K+D+K*A)
      (by positivity) (by positivity) ?_ ?_)
    · intro x hx
      change |T x+V x+R x|≤W*C*η^3+B*η
      refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
      have hT' : |T x|≤W*C*η^3 := by
        simp only [T,abs_mul,abs_of_nonneg hW]
        have hh := mul_le_mul (hSGood j hj x hx) (hYkGood x hx) (abs_nonneg _) (by positivity)
        nlinarith only [mul_le_mul_of_nonneg_left hh hW]
      have hV' : V x=0 := by simp [V,hJGood x hx]
      have hR' : |R x|≤B*η := by
        rw [show |R x|=|Y k x| * |P j x| by unfold R; rw [abs_mul],mul_comm]
        exact mul_le_mul (hPGood j hj x hx) (hYkGood x hx) (abs_nonneg _) hB
      rw [hV',abs_zero,add_zero]
      exact add_le_add hT' hR'
    · intro x
      change |T x+V x+R x|≤W*U*K+D+K*A
      exact (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans
        (add_le_add (add_le_add (hT x) (hV x)) (hR x)))
  have h := growingDensityHessian_localized_inversion_error hq hδ hδ₁ hqδ cov unit hCov hUnit
    (ε:=ε) (M:=M) (by dsimp only [ε]; positivity) (by dsimp only [M]; positivity)
    i m hGlob hLoc
  have hu : (∑' j, growingDensityHessianGreen q (i-j)*unit j)=growingDensityHessianGreen q (i-k) := by
    have he (j : ℤ) : growingDensityHessianGreen q (i-j)*unit j =
        if j=k then growingDensityHessianGreen q (i-k) else 0 := by
      by_cases hj : j=k <;> simp [unit,hj]
    simp_rw [he]
    exact tsum_ite_eq k (fun _ ↦ growingDensityHessianGreen q (i-k))
  rw [hu] at h
  exact h

end NHBandPoisson
