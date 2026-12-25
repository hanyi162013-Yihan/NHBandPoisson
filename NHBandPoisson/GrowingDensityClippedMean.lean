module

public import NHBandPoisson.GrowingDensityClippedCovariance
public import NHBandPoisson.GrowingDensityInteriorScore

/-! In the mean equation, the quadratic score contribution cancels in
the Green limit. The padded-window inverse controls the remaining errors. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

def growingDensityQuadraticScore (y : ℤ→ℝ) (j : ℤ) : ℝ :=
  (y (j+1)-y (j-1))*(y (j-1)+y (j+1)-2*y j)/54

theorem growingDensityQuadraticScore_eq (y : ℤ→ℝ) (j : ℤ) :
    growingDensityQuadraticScore y j =
      (y (j+1)^2-y (j-1)^2-2*(y (j+1)*y j)+2*(y (j-1)*y j))/54 := by
  unfold growingDensityQuadraticScore
  ring

private theorem growingDensityClippedProduct_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {K : ℝ} (hK : 0≤K)
    (Y : ℤ→Ω→ℝ) (hYm : ∀ i, Measurable (Y i)) (hY : ∀ i x, |Y i x|≤K)
    (i k : ℤ) : Integrable (fun x ↦ Y i x*Y k x) μ := by
  apply growingDensity_integrable_of_abs_bound μ ((hYm i).mul (hYm k)) (B:=K^2)
  intro x
  change |Y i x*Y k x|≤_
  rw [abs_mul,pow_two]
  exact mul_le_mul (hY i x) (hY k x) (abs_nonneg _) hK

theorem growingDensity_integral_quadraticScore_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℝ) {K : ℝ} (hK : 0≤K)
    (Y : ℤ→Ω→ℝ) (hYm : ∀ i, Measurable (Y i)) (hY : ∀ i x, |Y i x|≤K) (j : ℤ) :
    W*(∫ x,growingDensityQuadraticScore (fun i ↦ Y i x) j ∂μ) =
      (growingDensityClippedSecondMoment μ W Y (j+1) (j+1)-
        growingDensityClippedSecondMoment μ W Y (j-1) (j-1)-
        2*growingDensityClippedSecondMoment μ W Y (j+1) j+
        2*growingDensityClippedSecondMoment μ W Y (j-1) j)/54 := by
  let u := j-1
  let w := j+1
  let F (a b : ℤ) (x : Ω) := Y a x*Y b x
  have hF (a b : ℤ) : Integrable (F a b) μ :=
    growingDensityClippedProduct_integrable μ hK Y hYm hY a b
  let G (x : Ω) := F w w x-F u u x-2*F w j x
  have hG₁ : Integrable (fun x ↦ F w w x-F u u x) μ := (hF w w).sub (hF u u)
  have hG : Integrable G μ := hG₁.sub ((hF w j).const_mul 2)
  have hEq (x : Ω) : growingDensityQuadraticScore (fun i ↦ Y i x) j =
      (G x+2*F u j x)/54 := by
    rw [growingDensityQuadraticScore_eq]
    simp only [G,F,u,w,pow_two]
  simp_rw [hEq]
  rw [integral_div,integral_add hG ((hF u j).const_mul 2),integral_const_mul]
  have hGInt : (∫ x,G x ∂μ)=(∫ x,F w w x ∂μ)-(∫ x,F u u x ∂μ)-2*(∫ x,F w j x ∂μ) := by
    unfold G
    rw [integral_sub hG₁ ((hF w j).const_mul 2),integral_sub (hF w w) (hF u u),integral_const_mul]
  rw [hGInt]
  simp only [growingDensityClippedSecondMoment,F,u,w]
  ring

theorem abs_growingDensity_integral_quadraticScore_le_of_secondMoment_error
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W q : ℝ) {K ε : ℝ} (hK : 0≤K)
    (Y : ℤ→Ω→ℝ) (hYm : ∀ i, Measurable (Y i)) (hY : ∀ i x, |Y i x|≤K) (j : ℤ)
    (hCov : ∀ a ∈ ({j-1,j,j+1}:Set ℤ), ∀ b ∈ ({j-1,j,j+1}:Set ℤ),
      |growingDensityClippedSecondMoment μ W Y a b-growingDensityHessianGreen q (a-b)|≤ε) :
    |W*(∫ x,growingDensityQuadraticScore (fun i ↦ Y i x) j ∂μ)|≤ε/9 := by
  let C := growingDensityClippedSecondMoment μ W Y
  let G := growingDensityHessianGreen q
  let u := j-1
  let w := j+1
  have hu : u-j= -1 := by unfold u; omega
  have hw : w-j=1 := by unfold w; omega
  have he : G (w-w)-G (u-u)-2*G (w-j)+2*G (u-j)=0 := by
    have h := growingDensityInteriorScore_green_contraction q
    simp only [sub_self,hu,hw]
    dsimp only [G]
    linarith
  rw [growingDensity_integral_quadraticScore_eq μ W hK Y hYm hY]
  change |(C w w-C u u-2*C w j+2*C u j)/54|≤_
  let e (a b : ℤ) := C a b-G (a-b)
  have huMem : u ∈ ({j-1,j,j+1}:Set ℤ) := by simp [u]
  have hjMem : j ∈ ({j-1,j,j+1}:Set ℤ) := by simp
  have hwMem : w ∈ ({j-1,j,j+1}:Set ℤ) := by simp [w]
  have hAbs (a b : ℤ) (ha : a ∈ ({j-1,j,j+1}:Set ℤ)) (hb : b ∈ ({j-1,j,j+1}:Set ℤ)) :
      |e a b|≤ε := hCov a ha b hb
  rw [show C w w-C u u-2*C w j+2*C u j =
      e w w-e u u-2*e w j+2*e u j by dsimp only [e]; linarith only [he]]
  rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤54)]
  have hB : |e w w-e u u-2*e w j+2*e u j|≤6*ε := by
    have h2 (a : ℤ) (ha : a ∈ ({j-1,j,j+1}:Set ℤ)) : |2*e a j|≤2*ε := by
      rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
      exact mul_le_mul_of_nonneg_left (hAbs a j ha hjMem) (by norm_num)
    have hA := (abs_sub (e w w) (e u u)).trans
      (add_le_add (hAbs w w hwMem hwMem) (hAbs u u huMem huMem))
    calc
      _ ≤ |e w w-e u u-2*e w j|+|2*e u j| := abs_add_le _ _
      _ ≤ ((ε+ε)+2*ε)+2*ε := add_le_add
        ((abs_sub _ _).trans (add_le_add hA (h2 w hwMem))) (h2 u huMem)
      _ = _ := by ring
  linarith only [hB]

def growingDensityClippedMean {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (W : ℝ) (Y : ℤ→Ω→ℝ) (j : ℤ) : ℝ :=
  W*(∫ x,Y j x ∂μ)

set_option maxHeartbeats 1200000 in
/-- A quantitative form of the Step 5 mean equation. The approximation of
the log-prefactor score and the cubic energy residual are needed on the
good set in the padded window. -/
theorem growingDensityClippedMean_le_error
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {q δ W η C K U A σ εCov L : ℝ} (hq : 0≤q) (hδ : 0<δ) (hδ₁ : δ≤1) (hqδ : q≤1-δ)
    (hW : 0≤W) (hη : 0≤η) (hC : 0≤C) (hK : 0≤K) (hU : 0≤U) (hA : 0≤A)
    (hσ : 0≤σ) (hεCov : 0≤εCov) (hL : 0≤L) (i : ℤ) (m : ℕ)
    (Y S P : ℤ→Ω→ℝ) (b : ℤ→ℝ) (hb : ∀ j, |b j|≤L)
    (hYm : ∀ j, Measurable (Y j)) (hY : ∀ j x, |Y j x|≤K)
    (hSm : ∀ j, Measurable (S j)) (hPm : ∀ j, Measurable (P j))
    (good : Set Ω) (hGood : MeasurableSet good)
    (hS : ∀ j, (i-j).natAbs<m → ∀ x,
      |growingDensityHessian q (fun a ↦ Y a x) j+growingDensityQuadraticScore (fun a ↦ Y a x) j-S j x|≤U)
    (hSGood : ∀ j, (i-j).natAbs<m → ∀ x∈good,
      |growingDensityHessian q (fun a ↦ Y a x) j+growingDensityQuadraticScore (fun a ↦ Y a x) j-S j x|≤C*η^3)
    (hP : ∀ j, (i-j).natAbs<m → ∀ x, |P j x-b j|≤A)
    (hPGood : ∀ j, (i-j).natAbs<m → ∀ x∈good, |P j x-b j|≤σ)
    (hCov : ∀ j, (i-j).natAbs<m →
      ∀ a ∈ ({j-1,j,j+1}:Set ℤ), ∀ d ∈ ({j-1,j,j+1}:Set ℤ),
      |growingDensityClippedSecondMoment μ W Y a d-growingDensityHessianGreen q (a-d)|≤εCov)
    (hIBP : ∀ j, (i-j).natAbs<m → W*(∫ x,S j x ∂μ)=∫ x,P j x ∂μ) :
    let ε := W*C*η^3+σ+(W*U+A)*μ.real goodᶜ+εCov/9
    let M := (2/3)*W*K+L
    |growingDensityClippedMean μ W Y i-(∑' j,growingDensityHessianGreen q (i-j)*b j)| ≤
      (72/δ^2)*(ε+M*(1-δ/2)^m) := by
  intro ε M
  let mean := growingDensityClippedMean μ W Y
  let H (j : ℤ) (x : Ω) := growingDensityHessian q (fun a ↦ Y a x) j
  let Q (j : ℤ) (x : Ω) := growingDensityQuadraticScore (fun a ↦ Y a x) j
  have hq₁ : q≤1 := by linarith
  have hYI (j : ℤ) : Integrable (Y j) μ := growingDensity_integrable_of_abs_bound μ (hYm j) (hY j)
  have hMean (j : ℤ) : |mean j|≤W*K := by
    unfold mean growingDensityClippedMean
    rw [abs_mul,abs_of_nonneg hW]
    exact mul_le_mul_of_nonneg_left (growingDensity_abs_integral_le_bound μ (hYI j) (hY j)) hW
  have hGlob (j : ℤ) : |growingDensityHessian q mean j-b j|≤M :=
    (abs_sub _ _).trans ((add_le_add
      (growingDensityHessian_abs_le_of_bounded hq hq₁ hMean (by positivity) j) (hb j)).trans_eq (by unfold M; ring))
  have hLoc (j : ℤ) (hj : (i-j).natAbs<m) : |growingDensityHessian q mean j-b j|≤ε := by
    let D (x : Ω) := H j x+Q j x-S j x
    let R (x : Ω) := P j x-b j
    have hHm : Measurable (H j) := by unfold H growingDensityHessian; fun_prop
    have hQm : Measurable (Q j) := by unfold Q growingDensityQuadraticScore; fun_prop
    have hDm : Measurable D := ((hHm.add hQm).sub (hSm j))
    have hRm : Measurable R := (hPm j).sub_const _
    have hH : Integrable (H j) μ :=
      growingDensity_integrable_of_abs_bound μ hHm (fun x ↦
        growingDensityHessian_abs_le_of_bounded hq hq₁ (fun a ↦ hY a x) hK j)
    have hQ : Integrable (Q j) μ := by
      let U₁ (x : Ω) := Y (j+1) x-Y (j-1) x
      let U₂ (x : Ω) := Y (j-1) x+Y (j+1) x-2*Y j x
      have h1 (x : Ω) : |U₁ x|≤2*K := (abs_sub _ _).trans (by linarith [hY (j+1) x,hY (j-1) x])
      have h2 (x : Ω) : |U₂ x|≤4*K := by
        unfold U₂
        refine (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl |>.trans ?_)
        rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
        linarith [hY (j-1) x,hY (j+1) x,hY j x]
      apply growingDensity_integrable_of_abs_bound μ hQm (B:=2*K*(4*K)/54)
      intro x
      change |U₁ x*U₂ x/54|≤_
      rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤54),abs_mul]
      exact div_le_div_of_nonneg_right (mul_le_mul (h1 x) (h2 x) (abs_nonneg _) (by positivity)) (by norm_num)
    have hD : Integrable D μ := growingDensity_integrable_of_abs_bound μ hDm (hS j hj)
    have hR : Integrable R μ := growingDensity_integrable_of_abs_bound μ hRm (hP j hj)
    have hSI : Integrable (S j) μ := by
      have he : S j=fun x ↦ H j x+Q j x-D x := by funext x; unfold D; ring
      rw [he]
      exact (hH.add hQ).sub hD
    have hPI : Integrable (P j) μ := by
      have he : P j=fun x ↦ R x+b j := by funext x; unfold R; ring
      rw [he]
      exact hR.add (integrable_const _)
    have hQTerm : |W*(∫ x,Q j x ∂μ)|≤εCov/9 := by
      apply abs_growingDensity_integral_quadraticScore_le_of_secondMoment_error μ W q hK Y hYm hY
      exact hCov j hj
    have hEq : growingDensityHessian q mean j-b j = W*(∫ x,D x ∂μ)+(∫ x,R x ∂μ)-W*(∫ x,Q j x ∂μ) := by
      have hHess := growingDensityHessian_integral_mul μ q W Y (fun _ ↦ 1) j (fun a ↦ by simpa using hYI a)
      simp only [mul_one] at hHess
      change growingDensityHessian q mean j=W*(∫ x,H j x ∂μ) at hHess
      rw [hHess]
      have hDEq : (∫ x,D x ∂μ)=(∫ x,H j x ∂μ)+(∫ x,Q j x ∂μ)-(∫ x,S j x ∂μ) := by
        change (∫ x,(H j+Q j) x-S j x ∂μ)=_
        rw [integral_sub (hH.add hQ) hSI,integral_add' hH hQ]
      have hREq : (∫ x,R x ∂μ)=(∫ x,P j x ∂μ)-b j := by
        unfold R
        rw [integral_sub hPI (integrable_const _),integral_const,probReal_univ,one_smul]
      rw [hDEq,hREq,mul_sub,hIBP j hj]
      ring
    rw [hEq]
    have hDR : |W*(∫ x,D x ∂μ)+(∫ x,R x ∂μ)|≤W*C*η^3+σ+(W*U+A)*μ.real goodᶜ := by
      rw [← integral_const_mul,← integral_add (hD.const_mul W) hR]
      apply growingDensity_abs_integral_le_good_bad μ hGood
        ((hD.const_mul W).add hR) (by positivity) (by positivity)
      · intro x hx
        exact (abs_add_le _ _).trans (add_le_add
          (by rw [abs_mul,abs_of_nonneg hW]; simpa only [mul_assoc] using
            mul_le_mul_of_nonneg_left (hSGood j hj x hx) hW)
          (hPGood j hj x hx))
      · intro x
        exact (abs_add_le _ _).trans (add_le_add
          (by rw [abs_mul,abs_of_nonneg hW]; exact mul_le_mul_of_nonneg_left (hS j hj x) hW) (hP j hj x))
    exact (abs_sub _ _).trans (add_le_add hDR hQTerm)
  exact growingDensityHessian_localized_inversion_error hq hδ hδ₁ hqδ mean b hMean hb
    (ε:=ε) (M:=M) (by unfold ε; positivity) (by unfold M; positivity) i m hGlob hLoc

end NHBandPoisson
