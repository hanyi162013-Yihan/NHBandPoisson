module

public import NHBandPoisson.CrossoverPositiveDefectRelativeMass
public import NHBandPoisson.CrossoverPositiveDefectMarkedSectorIntegral
public import NHBandPoisson.CrossoverPositiveDefectMarkedVolume
public import NHBandPoisson.CrossoverPositiveMarkedLikelihood

/-! A test with a fourth moment under the retained Gaussian law
can be inserted into the relative positive defect-sector bound. -/

@[expose] public noncomputable section

open Filter MeasureTheory Matrix Set WithLp ProbabilityTheory
open scoped ENNReal

namespace NHBandPoisson

private theorem crossoverMarkedDefectCancelVolumes (V F Y T R Z : ℝ≥0∞) (j g : ℕ)
    (hV : V ≠ 0) (hV' : V ≠ ⊤) :
    (V*F^g)*(V⁻¹*(Y*T*R*(T*F)^j*Z)) =
      Y*T^(j+1)*R*(F^(j+g)*Z) := by
  rw [pow_succ,pow_add,mul_pow]
  calc
    _ = (V*V⁻¹)*(Y*(T^j*T)*R*(F^j*F^g*Z)) := by
      simp only [mul_assoc,mul_left_comm,mul_comm]
    _ = _ := by rw [ENNReal.mul_inv_cancel hV hV',one_mul]

private theorem crossoverMarkedDefectCombineVolumes (V Y T R F Z D : ℝ≥0∞) (j : ℕ) :
    D^j*(V⁻¹*(Y*T*R*(T*F)^j*Z)) = V⁻¹*Y*T*R*(D*(T*F))^j*Z := by
  simp only [mul_pow]
  ac_rfl

set_option maxHeartbeats 3200000 in
theorem exists_crossoverPositiveDefectSector_marked_relative_bounds (k : ℕ)
    {δ H : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hH : 0 < H) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ {ε : ℝ}, 0 < ε →
    ∃ r A B P b : ℝ, 0 < r ∧ 0 < A ∧ 0 < B ∧ 1 ≤ P ∧ 0 < b ∧
      (∀ x : HermitianMatrixCoordinates (k+1), ‖x‖ ≤ r →
        ∀ p, |ginibreHermitianTangentComponent x p| ≤ ε) ∧
      ∀ᶠ W : ℝ in atTop, ∀ (n : ℕ), 3 ≤ n+1 → ((n+1:ℕ):ℝ)/W ≤ H →
        ∀ {q : ℝ}, 0 ≤ q → q ≤ 1-δ → ∀ (D : Finset (Fin (n+1))),
          ∀ (M : (Fin (n+1) → HermitianMatrixCoordinates (k+1)) → ℝ≥0∞), Measurable M →
          ∀ (Q : ℝ≥0∞),
          let E := insert (Fin.last n) D
          let V := EuclideanSpace ℝ (Fin (n+1) × GinibreHermitianComponent (k+1))
          let μ := multivariateGaussian (0 : V) ((2*W)⁻¹ • (crossoverPositiveDefectPrecision k q c E)⁻¹)
          (∫⁻ x : V, (M (crossoverOpenFrameGaussianField (crossoverRetainedSiteProjection E x)))^4 ∂μ) ≤ Q →
          let X := HermitianMatrixCoordinates (k+1)
          let d := Fintype.card (GinibreHermitianComponent (k+1))
          let Z := ginibreFrameTangentFreePartition (k+1) n q W
          (∫⁻ y : Fin n → X, ({y | crossoverPositiveDefectSet r y = D} : Set (Fin n → X)).indicator
            (fun y => crossoverPositiveClosedHaarWeight W q y *
              M (crossoverPositiveClippedCoordinates (ginibreFrameCloseCoordinates y) E)) y) ≤
          Q^(1/4:ℝ)*ENNReal.ofReal (A*W^d*Real.exp (B*Real.sqrt W)*(P*Real.exp (-b*W))^D.card) * Z := by
  obtain ⟨c,hc,hc₁,hChart⟩ := exists_crossoverPositiveDefectChart_bounds k hδ
  refine ⟨c,hc,hc₁,?_⟩
  intro ε hε
  obtain ⟨ε₀,C,W₀,hε₀,hC,hW₀,hRet⟩ := exists_crossoverPositiveMarkedLikelihood_bound k hδ hδ₁ hc hc₁
  let η := min ε ε₀
  have hη : 0 < η := lt_min hε hε₀
  obtain ⟨r,a,hr,ha,hChart',hGap⟩ := hChart hη
  obtain ⟨D₀,hD₀,hBad⟩ := exists_lintegral_crossoverPositiveDefectBadWeight_le k hδ
  let K := GinibreHermitianComponent (k+1)
  let X := HermitianMatrixCoordinates (k+1)
  let d := Fintype.card K
  let c₀ := min (δ/9) c
  let F₀ := (2:ℝ)^Fintype.card (FlagLowerEntry (k+1))
  let S := c₀⁻¹^(3*d)
  let R₀ := Real.sqrt (3*Real.pi*H/δ)
  let A := Real.exp (C*H)*R₀^d*S
  let B := C*H
  let P := D₀*F₀*S
  let b := (δ/4)*a
  have hc₀ : 0 < c₀ := lt_min (by positivity) hc
  have hc₀₁ : c₀ ≤ 1 := (min_le_right _ _).trans hc₁
  have hF₀ : 1 ≤ F₀ := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have hS₀ : 1 ≤ c₀⁻¹ := by
    rw [← one_div,le_div_iff₀ hc₀,one_mul]
    exact hc₀₁
  have hS : 1 ≤ S := one_le_pow₀ hS₀
  have hP : 1 ≤ P := by
    unfold P
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hD₀ hF₀) hS
  have hR₀ : 0 < R₀ := by unfold R₀; positivity
  have hA : 0 < A := by unfold A; positivity [zero_lt_one.trans_le hS]
  refine ⟨r,A,B,P,b,hr,hA,mul_pos hC hH,hP,by unfold b; positivity,?_,?_⟩
  · exact fun x hx p ↦ ((hChart' x hx).1 p).trans (min_le_left _ _)
  filter_upwards [hBad,eventually_ge_atTop (max W₀ 1)] with W hBad' hW n hn hRatio q hq hBulk D M hM Q E V₀ μ hQ
  let J := Fin (n+1)
  let mark := Q^(1/4:ℝ)
  let j := (D.erase (Fin.last n)).card
  let g := Fintype.card {i : J // i ∉ E}
  let F := ginibreFrobeniusCoordinateVolumeFactor (k+1)
  let T := ENNReal.ofReal S
  let R := ENNReal.ofReal (Real.sqrt (3*Real.pi*((n+1:ℕ):ℝ)/(W*(1-q))))
  let V := ENNReal.ofReal (Real.sqrt (Real.pi/W))^d
  let Y₀ := ENNReal.ofReal (Real.exp (C*(((n+1:ℕ):ℝ)/W+((n+1:ℕ):ℝ)/Real.sqrt W)))
  let Y := mark*Y₀
  let Z := ginibreFrameTangentFreePartition (k+1) n q W
  let M₀ := ∫⁻ y, crossoverPositiveDefectBadWeight (k := k) D δ W y
  let M₁ := ∫⁻ y, crossoverPositiveDefectRetainedWeight (k := k) D q c η W y *
    M (crossoverPositiveRetainedField E y)
  let G (x : V₀) := M (crossoverOpenFrameGaussianField (crossoverRetainedSiteProjection E x))
  have hG : Measurable G := hM.comp (measurable_crossoverOpenFrameGaussianField.comp
    (crossoverRetainedSiteProjection E).continuous.measurable)
  have hW₁ : 1 ≤ W := (le_max_right _ _).trans hW
  have hWp : 0 < W := zero_lt_one.trans_le hW₁
  have hq' : 0 < 1-q := by linarith only [hδ,hBulk]
  have hE : E.card=j+1 := card_crossoverPositiveDeleted_eq n D
  have hng : j+g=n := card_crossoverPositiveDefect_free n D
  have hj : j ≤ D.card := Finset.card_le_card (Finset.erase_subset _ _)
  have hF : F = ENNReal.ofReal F₀ := by
    unfold F F₀ ginibreFrobeniusCoordinateVolumeFactor
    rw [ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤2),ENNReal.ofReal_ofNat]
  have hVpos : V ≠ 0 := pow_ne_zero _ ((ENNReal.ofReal_pos.mpr (by positivity)).ne')
  have hVfin : V ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hFpos : F ≠ 0 := by rw [hF]; exact (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hF₀)).ne'
  have hFfin : F ≠ ⊤ := ginibreFrobeniusCoordinateVolumeFactor_ne_top _
  have hFixed (i : J) : (finRotate (n+1)).symm i ≠ i := fun h ↦
    finRotate_ne_self hn i (by simpa only [Equiv.apply_symm_apply] using
      (congrArg (finRotate (n+1)) h).symm)
  have hGaussian := hRet (finRotate (n+1)) hFixed hq hBulk ((le_max_left _ _).trans hW)
    hη (min_le_right _ _) E (crossoverPositiveRegularEdges E) G hG hQ
  have hComplete := lintegral_crossoverPositiveDefectRetainedWeight_completed_marked k n D q c η hWp M hM
  dsimp only at hGaussian hComplete
  change (ENNReal.ofReal (Real.sqrt (Real.pi/W)))^(E.card*d)*(F^g*M₁) = _ at hComplete
  rw [Nat.mul_comm E.card d,pow_mul] at hComplete
  rw [← hComplete] at hGaussian
  change V^E.card * (F^g*M₁) ≤ (Y₀*mark)*_ at hGaussian
  rw [mul_comm Y₀ mark] at hGaussian
  have hDef := lintegral_crossoverPositiveDefectPrecision_le_pinned k n hq hδ hδ₁ hBulk hc hc₁ hWp E
  have hK := pow_lintegral_ginibreScalarTangentFreeWeight k n q W
  dsimp only at hDef
  rw [hK] at hDef
  have hD : ENNReal.ofReal (Real.sqrt (c₀⁻¹^(3*E.card)))^d ≤ T^E.card := by
    have hOne : 1 ≤ c₀⁻¹^(3*E.card) := one_le_pow₀ hS₀
    have h := Real.sqrt_le_self_iff.mpr (Or.inr hOne)
    refine (pow_le_pow_left' (ENNReal.ofReal_le_ofReal h) d).trans_eq ?_
    unfold T S
    rw [ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_pow (by positivity),
      ← pow_mul,← pow_mul,show 3*E.card*d=3*d*E.card by ring]
  have hGold : V^E.card * (F^g*M₁) ≤ Y * T^E.card * R^d * (F^n * Z) := by
    have hVolume : _ ≤ (T^E.card * R^d) * (F^n * Z) :=
      hDef.trans (mul_le_mul' (mul_le_mul' hD le_rfl) le_rfl)
    exact hGaussian.trans ((mul_le_mul' (a := Y) le_rfl hVolume).trans_eq (by simp only [mul_assoc]))
  let L := V*F^g
  have hLpos : L ≠ 0 := mul_ne_zero hVpos (pow_ne_zero _ hFpos)
  have hLfin : L ≠ ⊤ := ENNReal.mul_ne_top hVfin (ENNReal.pow_ne_top hFfin)
  let N := V⁻¹*(Y*T*R^d*(T*F)^j*Z)
  have hLeft : L*(V^j*M₁) = V^E.card*(F^g*M₁) := by
    rw [hE,pow_succ]
    unfold L
    ac_rfl
  have hRight : L*N = Y*T^E.card*R^d*(F^n*Z) := by
    rw [hE,← hng]
    exact crossoverMarkedDefectCancelVolumes V F Y T (R^d) Z j g hVpos hVfin
  have hG₁ : V^j*M₁ ≤ N := by
    have h := mul_le_mul' (a := L⁻¹) le_rfl (hLeft.le.trans (hGold.trans hRight.symm.le))
    simpa only [← mul_assoc,ENNReal.inv_mul_cancel hLpos hLfin,one_mul] using h
  have hG₀ : M₀ ≤ (ENNReal.ofReal D₀*V)^j := hBad' n D
  have hR : R^d ≤ ENNReal.ofReal (R₀^d) := by
    rw [ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
    apply pow_le_pow_left'
    apply ENNReal.ofReal_le_ofReal
    apply Real.sqrt_le_sqrt
    rw [← div_div, mul_div_assoc]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hRatio (by positivity)) hq'.le).trans
      (div_le_div_of_nonneg_left (by positivity) hδ (by linarith only [hBulk]))
  have hV : V⁻¹ ≤ ENNReal.ofReal (W^d) := by
    unfold V
    have hRoot : 0 < Real.sqrt (Real.pi/W) := by positivity
    rw [← ENNReal.ofReal_pow hRoot.le,← ENNReal.ofReal_inv_of_pos (pow_pos hRoot _)]
    apply ENNReal.ofReal_le_ofReal
    rw [← inv_pow]
    apply pow_le_pow_left₀ (inv_nonneg.mpr hRoot.le)
    rw [← one_div,div_le_iff₀ (by positivity : 0 < Real.sqrt (Real.pi/W))]
    have hSqrt : W⁻¹ ≤ Real.sqrt (Real.pi/W) := by
      apply (Real.le_sqrt (inv_nonneg.mpr hWp.le) (by positivity)).2
      rw [inv_pow,← one_div]
      have hπ : (1:ℝ)≤Real.pi := by linarith only [Real.pi_gt_three]
      calc
        1/W^2 ≤ 1/W := by
          apply div_le_div_of_nonneg_left zero_le_one hWp
          nlinarith only [mul_nonneg hWp.le (sub_nonneg.mpr hW₁)]
        _ ≤ _ := div_le_div_of_nonneg_right hπ hWp.le
    rw [← mul_inv_cancel₀ hWp.ne']
    exact mul_le_mul_of_nonneg_left hSqrt hWp.le
  have hY' : Y₀ ≤ ENNReal.ofReal (Real.exp B*Real.exp (B*Real.sqrt W)) := by
    rw [← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hSqrt : (((n+1:ℕ):ℝ)/Real.sqrt W) ≤ H*Real.sqrt W := by
      have h := mul_le_mul_of_nonneg_right hRatio (Real.sqrt_nonneg W)
      have he : (((n+1:ℕ):ℝ)/W)*Real.sqrt W = (((n+1:ℕ):ℝ)/Real.sqrt W) := by
        apply (eq_div_iff (Real.sqrt_ne_zero'.mpr hWp)).2
        rw [mul_assoc,Real.mul_self_sqrt hWp.le,div_mul_cancel₀ _ hWp.ne']
      rwa [he] at h
    rw [mul_add]
    exact add_le_add (by unfold B; exact mul_le_mul_of_nonneg_left hRatio hC.le)
      (by unfold B; simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hSqrt hC.le)
  have hNorm : M₀*M₁ ≤ mark*ENNReal.ofReal (A*W^d*Real.exp (B*Real.sqrt W)*P^D.card)*Z := by
    have hP' : (ENNReal.ofReal D₀*(T*F))^j ≤ ENNReal.ofReal (P^D.card) := by
      unfold T
      rw [hF,← ENNReal.ofReal_mul (zero_lt_one.trans_le hS).le,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ D₀),← ENNReal.ofReal_pow (by positivity),mul_comm S F₀]
      exact ENNReal.ofReal_le_ofReal (by simpa only [P,mul_assoc] using pow_le_pow_right₀ hP hj)
    calc
      _ ≤ (ENNReal.ofReal D₀)^j*N := by
        refine (mul_le_mul' hG₀ le_rfl).trans ?_
        rw [mul_pow,mul_assoc]
        exact mul_le_mul' le_rfl hG₁
      _ = V⁻¹*Y*T*R^d*(ENNReal.ofReal D₀*(T*F))^j*Z := by
        exact crossoverMarkedDefectCombineVolumes V Y T (R^d) F Z (ENNReal.ofReal D₀) j
      _ ≤ ENNReal.ofReal (W^d)*(mark*ENNReal.ofReal (Real.exp B*Real.exp (B*Real.sqrt W)))*T*
          ENNReal.ofReal (R₀^d)*ENNReal.ofReal (P^D.card)*Z := by
        exact mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul'
          (mul_le_mul' hV (mul_le_mul' le_rfl hY')) le_rfl) hR) hP') le_rfl
      _ = _ := by
        have ha₁ : 0 ≤ W^d := by positivity
        have ha₂ : 0 ≤ W^d*(Real.exp B*Real.exp (B*Real.sqrt W)) := by positivity
        have ha₃ : 0 ≤ W^d*(Real.exp B*Real.exp (B*Real.sqrt W))*S :=
          mul_nonneg ha₂ (zero_lt_one.trans_le hS).le
        have ha₄ : 0 ≤ W^d*(Real.exp B*Real.exp (B*Real.sqrt W))*S*R₀^d := by positivity
        rw [mul_left_comm (ENNReal.ofReal (W^d)) mark]
        simp only [mul_assoc]
        apply congrArg (fun z => mark*z)
        simp only [← mul_assoc]
        unfold T
        rw [← ENNReal.ofReal_mul ha₁,← ENNReal.ofReal_mul ha₂,← ENNReal.ofReal_mul ha₃,
          ← ENNReal.ofReal_mul ha₄]
        congr 2
        unfold A B
        ring
  have hSec := lintegral_crossoverPositiveDefectSector_marked_le D hq hWp.le hδ.le hBulk hChart' hGap M hM
  rw [show -(δ/4)*a*W*(D.card:ℝ) = -b*W*D.card by unfold b; ring] at hSec
  refine hSec.trans ?_
  change ENNReal.ofReal (Real.exp (-b*W*D.card))*M₀*M₁ ≤ _
  rw [mul_assoc]
  refine (mul_le_mul' le_rfl hNorm).trans_eq ?_
  have he : Real.exp (-b*W*(D.card:ℝ)) = (Real.exp (-b*W))^D.card := by
    rw [mul_comm (-b*W),Real.exp_nat_mul]
  change ENNReal.ofReal (Real.exp (-b*W*D.card))*(mark*ENNReal.ofReal _*Z) = mark*ENNReal.ofReal _*Z
  rw [← mul_assoc,← mul_assoc,mul_comm (ENNReal.ofReal (Real.exp (-b*W*D.card))) mark,
    mul_assoc mark,← ENNReal.ofReal_mul (Real.exp_nonneg _),he,mul_pow]
  congr 3
  ring

end NHBandPoisson
