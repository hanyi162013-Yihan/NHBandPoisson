module

public import NHBandPoisson.PinnedRingGibbsSublinearWidthLimit
public import NHBandPoisson.ExponentialTiltReverseEventBound
public import NHBandPoisson.ExponentialTiltQuadraticTestBounds

/-! When the length-to-width ratio and the contribution of the prefactor
are bounded, rare Gaussian events are still rare for the actual Gibbs law. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 4400000 in
theorem exists_integral_and_measureReal_pinnedRingGibbsProbabilityLaw_comp_of_clipping {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ C > (0 : ℝ), ∀ {q W L u : ℝ}, 0 ≤ q → q ≤ 1 - δ →
      (_hW : 0 < W) → (_hL : 0 ≤ L) → L < W / 2 → 0 < u →
      ∀ k : ℕ, 2 ≤ k + 1 → ∀ H : RingIncrements (k + 1) → ℝ, Measurable H →
      (∀ x y, H x - H y ≤ L * ∑ i, |x.val i - y.val i|) →
      ∀ hFin : (∫⁻ y, gibbsWeight q W H y ∂pinnedIncrementMeasure k) ≠ ∞,
      let r := gibbsIncrementRadius δ W L u
      let T := Real.sqrt W * r
      let e := 2 * ((k + 1 : ℕ) : ℝ) * Real.exp (-u)
      let K := Real.exp (16 * C * (((k + 1 : ℕ) : ℝ) / W + ((k + 1 : ℕ) : ℝ) * L ^ 2 / W))
      2 * r ≤ 1 → 16 * C * T ^ 3 / W ≤ 1 →
      let P := (pinnedRingGibbsProbabilityLaw k q W H hFin : Measure (RingIncrements (k + 1)))
      let Q := (quadraticRingGaussianIncrementLaw q W k : Measure (RingIncrements (k + 1)))
      let d := e + K * Real.sqrt e
      (∀ ψ : RingIncrements (k + 1) → ℝ, Measurable ψ → ∀ B : ℝ, 0 ≤ B → (∀ x, |ψ x| ≤ B) →
        |∫ x, ψ x ∂P| ≤ 2 * B * d + K * Real.sqrt (∫ x, ψ x ^ 2 ∂Q) ∧
        |∫ x, ψ x ∂Q| ≤ K * Real.sqrt ((∫ x, ψ x ^ 2 ∂P) + 2 * B ^ 2 * d)) ∧
      ∀ {S : Set (RingIncrements (k + 1))}, MeasurableSet S →
        P.real S ≤ e + K * (Real.sqrt e + Real.sqrt (Q.real S)) ∧
          Q.real S ≤ K * (Real.sqrt d + Real.sqrt (P.real S)) := by
  obtain ⟨C₀, hC₀, hEnergy⟩ := exists_integral_exp_centered_ringClippedEnergyOnIncrements_le_of_bulk hδ hδ'
  let C := C₀ + (24 / δ) ^ 2 + 1
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C, hC, ?_⟩
  intro q W L u hq hqB hW hL hgap hu k hk H hH hLip hFin r T e K hr hSmall
  let ℓ := k + 1
  let M : ℝ := ℓ
  let P := (pinnedRingGibbsProbabilityLaw k q W H hFin : Measure (RingIncrements ℓ))
  let Q := (quadraticRingGaussianIncrementLaw q W k : Measure (RingIncrements ℓ))
  let A := incrementCube ℓ r
  let F := ringClippedEnergyOnIncrements (ℓ := ℓ) q W T
  let H' (x : RingIncrements ℓ) := H x - H 0
  let G := H' ∘ ringIncrementClip r
  let V (x : RingIncrements ℓ) := F x + G x
  have hq' : q < 1 := by linarith only [hδ, hqB]
  have hr₀ : 0 < r := by
    have he : 0 < 28 * u / W := div_pos (mul_pos (by norm_num) hu) hW
    unfold r gibbsIncrementRadius
    exact div_pos (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (by positivity) (Real.sqrt_pos.mpr he))) hδ
  have hT₀ : 0 < T := mul_pos (Real.sqrt_pos.mpr hW) hr₀
  have hT : 2 * T ≤ Real.sqrt W := by
    have h := mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg W)
    unfold T
    linarith only [h]
  have hA : MeasurableSet A := measurableSet_incrementCube _ _
  have hFM : Measurable F := measurable_ringClippedEnergyOnIncrements _ _ _ _
  have hH'M : Measurable H' := hH.sub_const _
  have hGM : Measurable G := hH'M.comp (continuous_ringIncrementClip r).measurable
  have hVM : Measurable V := hFM.add hGM
  have hH'L (x y : RingIncrements ℓ) : H' x - H' y ≤ L * ∑ i, |x.val i - y.val i| := by
    unfold H'
    linarith only [hLip x y]
  obtain ⟨B, hB⟩ := exists_abs_ringSmoothClippedEnergyLogRatio_le hq hq'.le hW hT₀ hT ℓ
  have hFB (x : RingIncrements ℓ) : |F x| ≤ B :=
    hB (WithLp.toLp 2 (fun i ↦ Real.sqrt W * x.val i))
  let D := L * (M * (2 * r))
  have hGB (x : RingIncrements ℓ) : |G x| ≤ D := by
    let y := ringIncrementClip r x
    have hY (i : Fin ℓ) : |y.val i| ≤ 2 * r :=
      ringIncrementClip_mem_cube (Nat.zero_lt_succ _) hr₀.le x i
    have hp := hLip y 0
    have hn := hLip 0 y
    simp only [Submodule.coe_zero, Pi.zero_apply, sub_zero, zero_sub, abs_neg] at hp hn
    have h : |H y - H 0| ≤ L * ∑ i, |y.val i| := abs_le.mpr ⟨by linarith only [hn], hp⟩
    have hs : (∑ i, |y.val i|) ≤ M * (2 * r) :=
      (Finset.sum_le_sum fun i _ ↦ hY i).trans_eq (by simp [M, nsmul_eq_mul])
    exact h.trans (mul_le_mul_of_nonneg_left hs hL)
  have hVB (x : RingIncrements ℓ) : |V x| ≤ B + D :=
    (abs_add_le _ _).trans (add_le_add (hFB x) (hGB x))
  have hESmall : C₀ * (4 : ℝ) ^ 2 * T ^ 3 / W ≤ 1 := by
    refine le_trans ?_ hSmall
    have h : C₀ ≤ C := by unfold C; linarith only [sq_nonneg (24 / δ)]
    rw [show (4 : ℝ) ^ 2 = 16 by norm_num]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith only [h] : C₀ * 16 ≤ 16 * C) (pow_nonneg hT₀.le 3)) hW.le
  let mF := ∫ x, F x ∂Q
  let mG := ∫ x, G x ∂Q
  have hVMean : ∫ x, V x ∂Q = mF + mG :=
    integral_add (integrable_of_measurable_abs_le hFM hFB) (integrable_of_measurable_abs_le hGM hGB)
  have hSecond (t : ℝ) (ht : t ^ 2 = 4) : (∫ x, Real.exp (t * (V x - ∫ y, V y ∂Q)) ∂Q) ≤ K := by
    have hT₂ : (2 * t) ^ 2 = (4 : ℝ) ^ 2 := by nlinarith only [ht]
    have hFE := hEnergy hq hqB k hW hT₀ hT (2 * t) (by rwa [hT₂])
    have hGE := centered_clippedRingLogPrefactor_exp_le hq hδ hδ' hqB hW hL k H' hH'M hH'L
      (2 * t) (r := r) ⟨D, hGB⟩
    let X (x : RingIncrements ℓ) := Real.exp (t * (F x - mF))
    let Y (x : RingIncrements ℓ) := Real.exp (t * (G x - mG))
    have hX : (fun x ↦ X x ^ 2) = fun x ↦ Real.exp ((2 * t) * (F x - mF)) := by
      funext x
      simp only [X, ← Real.exp_nat_mul, Nat.cast_ofNat, mul_assoc]
    have hY : (fun x ↦ Y x ^ 2) = fun x ↦ Real.exp ((2 * t) * (G x - mG)) := by
      funext x
      simp only [Y, ← Real.exp_nat_mul, Nat.cast_ofNat, mul_assoc]
    have hXSq : Integrable (fun x ↦ X x ^ 2) Q := by
      rw [hX]
      exact integrable_exp_of_measurable_abs_le (M := |2 * t| * (B + |mF|))
        ((hFM.sub_const mF).const_mul _) fun x ↦ by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hFB x) le_rfl)) (abs_nonneg _)
    have hYSq : Integrable (fun x ↦ Y x ^ 2) Q := by
      rw [hY]
      exact integrable_exp_of_measurable_abs_le (M := |2 * t| * (D + |mG|))
        ((hGM.sub_const mG).const_mul _) fun x ↦ by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hGB x) le_rfl)) (abs_nonneg _)
    have hXInt : (∫ x, X x ^ 2 ∂Q) ≤ K := by
      rw [hX]
      refine hFE.trans (Real.exp_le_exp.mpr ?_)
      have hC' : C₀ ≤ C := by unfold C; linarith only [sq_nonneg (24 / δ)]
      change C₀ * (2 * t) ^ 2 * (M / W) ≤ 16 * C * (M / W + M * L ^ 2 / W)
      rw [hT₂, show (4 : ℝ) ^ 2 = 16 by norm_num]
      calc
        _ ≤ C * 16 * (M / W) := by gcongr
        _ ≤ _ := by nlinarith only [show 0 ≤ C * (M * L ^ 2 / W) by unfold M; positivity]
    have hYInt : (∫ x, Y x ^ 2 ∂Q) ≤ K := by
      rw [hY]
      refine hGE.trans (Real.exp_le_exp.mpr ?_)
      have hC' : (24 / δ) ^ 2 ≤ C := by unfold C; linarith only [hC₀]
      have he : (4 : ℝ) ^ 2 * (24 * L / δ) ^ 2 * M / W = 16 * (24 / δ) ^ 2 * (M * L ^ 2 / W) := by ring
      change (2 * t) ^ 2 * (24 * L / δ) ^ 2 * M / W ≤ 16 * C * (M / W + M * L ^ 2 / W)
      rw [hT₂, he]
      calc
        _ ≤ 16 * C * (M * L ^ 2 / W) := by gcongr
        _ ≤ _ := by nlinarith only [show 0 ≤ C * (M / W) by unfold M; positivity]
    have hJ (x : RingIncrements ℓ) : Real.exp (t * (V x - ∫ y, V y ∂Q)) = X x * Y x := by
      rw [hVMean, ← Real.exp_add]
      unfold V
      congr 1
      ring
    simp_rw [hJ]
    have hXI : MemLp X 2 Q := (memLp_two_iff_integrable_sq (((hFM.sub_const _).const_mul _).exp.aestronglyMeasurable)).mpr hXSq
    have hYI : MemLp Y 2 Q := (memLp_two_iff_integrable_sq (((hGM.sub_const _).const_mul _).exp.aestronglyMeasurable)).mpr hYSq
    have h := integral_mul_norm_le_sqrt_integral_sq hXI hYI
    have hX₀ (x : RingIncrements ℓ) : ‖X x‖ = X x := Real.norm_of_nonneg (Real.exp_pos _).le
    have hY₀ (x : RingIncrements ℓ) : ‖Y x‖ = Y x := Real.norm_of_nonneg (Real.exp_pos _).le
    simp only [hX₀, hY₀] at h
    exact h.trans ((mul_le_mul (Real.sqrt_le_sqrt hXInt) (Real.sqrt_le_sqrt hYInt)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (Real.exp_pos _).le))
  let R := Q.tilted V
  have hRI : Integrable (fun x ↦ Real.exp (V x)) Q := integrable_exp_of_measurable_abs_le hVM hVB
  let : IsProbabilityMeasure R := isProbabilityMeasure_tilted hRI
  have hK : 1 ≤ K := Real.one_le_exp (by positivity)
  have hRK {U : Set (RingIncrements ℓ)} (hU : MeasurableSet U) :
      R.real U ≤ K * Real.sqrt (Q.real U) := by
    refine (measureReal_tilted_le_sqrt_of_centered_exp_secondMoment Q hVM hVB (hSecond 2 (by norm_num)) hU).trans ?_
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_self_iff.mpr (Or.inr hK)) (Real.sqrt_nonneg _)
  have hP' : P = Q.tilted (ringGibbsLogRatio q W H) :=
    toMeasure_pinnedRingGibbsProbabilityLaw_eq_tilt hq hδ hδ' hqB hW hgap k hH hLip hFin
  have hU := (ringGibbsLogRatio_tilt_eq_density hq hδ hδ' hqB hW hgap k hH hLip).1
  have hPR : tvDist P R ≤ 2 * (P.real Aᶜ + R.real Aᶜ) := by
    rw [hP']
    refine tvDist_tilts_le_of_eq_on Q hU hRI hA fun x hx ↦ ?_
    have ht : T / Real.sqrt W = r := by unfold T; field_simp [(Real.sqrt_pos.mpr hW).ne']
    have hx' : x ∈ incrementCube ℓ (T / Real.sqrt W) := ht.symm ▸ hx
    have hFx := ringClippedEnergyOnIncrements_eq_of_mem_cube (q := q) hW hx'
    change _ = F x + (H (ringIncrementClip r x) - H 0)
    rw [ringIncrementClip_eq_self hx, show F x = _ from hFx]
    unfold ringGibbsLogRatio
    ring
  have hSmall' : 2 * (2 * L / W + Real.sqrt (28 * u / W)) ≤ 1 / 4 := by
    have hEq : δ * r = 1000 * (2 * L / W + Real.sqrt (28 * u / W)) := by
      unfold r gibbsIncrementRadius
      field_simp [hδ.ne']
    have h := mul_le_mul hδ' (show r ≤ 1 / 2 by linarith only [hr]) hr₀.le zero_le_one
    nlinarith only [hEq, h]
  have hPTail : P.real Aᶜ ≤ e :=
    measureReal_pinnedRingGibbsProbabilityLaw_cube_compl_le hq hδ hδ' hqB hW hL hgap hu.le hSmall' k hk hH hLip hFin
  have hQTail : Q.real Aᶜ ≤ e :=
    (measureReal_quadraticRingGaussianIncrementLaw_cube_compl_le hq hδ hδ' hqB hW hr₀.le k).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
        (score_radius_gaussian_tail_exponent_le hδ hδ' hW hL hu.le))) (by positivity))
  have hRTail := (hRK hA.compl).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hQTail) (Real.exp_pos _).le)
  let d := e + K * Real.sqrt e
  have hTV₀ : tvDist P R ≤ 2 * d := by
    unfold d
    linarith only [hPR, hPTail, hRTail]
  have hPAC : P ≪ R := by
    rw [hP']
    exact (tilted_absolutelyContinuous Q _).trans (absolutelyContinuous_tilted hRI)
  refine ⟨?_, ?_⟩
  · intro ψ hψ B hB hψB
    have h := abs_integral_tilted_comparison_of_centered_exp_secondMoments Q hVM hVB
      (hSecond 2 (by norm_num)) (hSecond (-2) (by norm_num)) hψ hB hψB
    have hD := abs_integral_sub_le_tvDist_of_absolutelyContinuous P R hPAC hψ hψB
    have hK₂ : Real.sqrt K ≤ K := Real.sqrt_le_self_iff.mpr (Or.inr hK)
    constructor
    · have he : (∫ x, ψ x ∂P) = ((∫ x, ψ x ∂P) - ∫ x, ψ x ∂R) + ∫ x, ψ x ∂R := by ring
      rw [he]
      refine (abs_add_le _ _).trans (add_le_add ?_ (h.1.trans
        (mul_le_mul_of_nonneg_right hK₂ (Real.sqrt_nonneg _))))
      exact hD.trans ((mul_le_mul_of_nonneg_left hTV₀ hB).trans_eq (by ring))
    · have hψ₂ (x : RingIncrements ℓ) : |ψ x ^ 2| ≤ B ^ 2 := by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hψB x) 2
      have hB₂ := abs_integral_sub_le_tvDist_of_absolutelyContinuous P R hPAC (hψ.pow_const 2) hψ₂
      have he : (∫ x, ψ x ^ 2 ∂R) ≤ (∫ x, ψ x ^ 2 ∂P) + 2 * B ^ 2 * d := by
        rw [abs_sub_comm] at hB₂
        have h' := (le_abs_self _).trans hB₂
        have h'' := mul_le_mul_of_nonneg_left hTV₀ (sq_nonneg B)
        nlinarith only [h', h'']
      exact h.2.trans (mul_le_mul hK₂ (Real.sqrt_le_sqrt he) (Real.sqrt_nonneg _) (Real.exp_pos _).le)
  intro S hS
  have hTV := (abs_probReal_sub_le_half_tvDist P R hS).trans
    (show tvDist P R / 2 ≤ e + K * Real.sqrt e by linarith only [hPR, hPTail, hRTail])
  constructor
  · change P.real S ≤ _
    rw [mul_add]
    linarith only [(le_abs_self _).trans hTV, hRK hS]
  · change Q.real S ≤ _
    have hQR := measureReal_le_sqrt_tilted_of_centered_exp_secondMoments Q hVM hVB hK
      (hSecond 2 (by norm_num)) (hSecond (-2) (by norm_num)) hS
    have hRS : R.real S ≤ e + K * Real.sqrt e + P.real S := by
      rw [abs_sub_comm] at hTV
      linarith only [(le_abs_self _).trans hTV]
    have hSqrt : Real.sqrt (e + K * Real.sqrt e + P.real S) ≤
        Real.sqrt (e + K * Real.sqrt e) + Real.sqrt (P.real S) := by
      have hCut : 0 ≤ e + K * Real.sqrt e := by unfold e K; positivity
      have hMass : 0 ≤ P.real S := measureReal_nonneg
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith only [Real.sq_sqrt hCut, Real.sq_sqrt hMass,
        mul_nonneg (Real.sqrt_nonneg (e + K * Real.sqrt e)) (Real.sqrt_nonneg (P.real S))]
    exact hQR.trans (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hRS).trans hSqrt) (Real.exp_pos _).le)

theorem exists_measureReal_pinnedRingGibbsProbabilityLaw_comp_of_clipping {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ C > (0 : ℝ), ∀ {q W L u : ℝ}, 0 ≤ q → q ≤ 1 - δ →
      (_hW : 0 < W) → (_hL : 0 ≤ L) → L < W / 2 → 0 < u →
      ∀ k : ℕ, 2 ≤ k + 1 → ∀ H : RingIncrements (k + 1) → ℝ, Measurable H →
      (∀ x y, H x - H y ≤ L * ∑ i, |x.val i - y.val i|) →
      ∀ hFin : (∫⁻ y, gibbsWeight q W H y ∂pinnedIncrementMeasure k) ≠ ∞,
      let r := gibbsIncrementRadius δ W L u
      let T := Real.sqrt W * r
      let e := 2 * ((k + 1 : ℕ) : ℝ) * Real.exp (-u)
      let K := Real.exp (16 * C * (((k + 1 : ℕ) : ℝ) / W + ((k + 1 : ℕ) : ℝ) * L ^ 2 / W))
      2 * r ≤ 1 → 16 * C * T ^ 3 / W ≤ 1 →
      ∀ {S : Set (RingIncrements (k + 1))}, MeasurableSet S →
        let P := (pinnedRingGibbsProbabilityLaw k q W H hFin : Measure (RingIncrements (k + 1)))
        let Q := (quadraticRingGaussianIncrementLaw q W k : Measure (RingIncrements (k + 1)))
        P.real S ≤ e + K * (Real.sqrt e + Real.sqrt (Q.real S)) ∧
          Q.real S ≤ K * (Real.sqrt (e + K * Real.sqrt e) + Real.sqrt (P.real S)) := by
  obtain ⟨C, hC, h⟩ := exists_integral_and_measureReal_pinnedRingGibbsProbabilityLaw_comp_of_clipping hδ hδ'
  refine ⟨C, hC, ?_⟩
  intro q W L u hq hqB hW hL hgap hu k hk H hH hLip hFin r T e K hr hSmall S hS
  exact (h hq hqB hW hL hgap hu k hk H hH hLip hFin hr hSmall).2 hS

theorem exists_measureReal_pinnedRingGibbsProbabilityLaw_le_of_clipping {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ C > (0 : ℝ), ∀ {q W L u : ℝ}, 0 ≤ q → q ≤ 1 - δ →
      (_hW : 0 < W) → (_hL : 0 ≤ L) → L < W / 2 → 0 < u →
      ∀ k : ℕ, 2 ≤ k + 1 → ∀ H : RingIncrements (k + 1) → ℝ, Measurable H →
      (∀ x y, H x - H y ≤ L * ∑ i, |x.val i - y.val i|) →
      ∀ hFin : (∫⁻ y, gibbsWeight q W H y ∂pinnedIncrementMeasure k) ≠ ∞,
      let r := gibbsIncrementRadius δ W L u
      let T := Real.sqrt W * r
      let e := 2 * ((k + 1 : ℕ) : ℝ) * Real.exp (-u)
      let K := Real.exp (16 * C * (((k + 1 : ℕ) : ℝ) / W + ((k + 1 : ℕ) : ℝ) * L ^ 2 / W))
      2 * r ≤ 1 → 16 * C * T ^ 3 / W ≤ 1 →
      ∀ {S : Set (RingIncrements (k + 1))}, MeasurableSet S →
        (pinnedRingGibbsProbabilityLaw k q W H hFin : Measure (RingIncrements (k + 1))).real S ≤
          e + K * (Real.sqrt e +
            Real.sqrt ((quadraticRingGaussianIncrementLaw q W k : Measure (RingIncrements (k + 1))).real S)) := by
  obtain ⟨C, hC, h⟩ := exists_measureReal_pinnedRingGibbsProbabilityLaw_comp_of_clipping hδ hδ'
  refine ⟨C, hC, ?_⟩
  intro q W L u hq hqB hW hL hgap hu k hk H hH hLip hFin r T e K hr hSmall S hS
  exact (h hq hqB hW hL hgap hu k hk H hH hLip hFin hr hSmall hS).1

end NHBandPoisson
