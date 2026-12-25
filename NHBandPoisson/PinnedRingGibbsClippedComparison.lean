module

public import NHBandPoisson.RingIncrementClipping
public import NHBandPoisson.RingGibbsLogRatioCubeLipschitz
public import NHBandPoisson.GaussianProductLipschitzMoment
public import NHBandPoisson.ExponentialTiltSecondMoment
public import NHBandPoisson.PinnedRingGibbsQuadraticComparison
public import NHBandPoisson.PoissonSwitchBridgeEnergySmallDeficitKolmogorov

/-! Comparing the clipped log tilt in Gaussian coordinates yields a
finite-size total-variation estimate that uses the square of its
coordinate Lipschitz constant. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 12000000 in
theorem exists_tvDist_pinnedRingGibbsProbabilityLaw_le_of_clipping :
    ∃ C > (0:ℝ), ∀ {q δ W L u : ℝ} (_hq : 0 ≤ q) (_hδ : 0 < δ) (_hδ' : δ ≤ 1)
      (_hBulk : q ≤ 1-δ) (_hW : 0 < W) (_hL : 0 ≤ L) (_hgap : L < W/2) (_hu : 0 ≤ u)
      (_hSmall : 2*(2*L/W+Real.sqrt (28*u/W)) ≤ 1/4)
      (k : ℕ) (_hk : 2 ≤ k+1) {H : RingIncrements (k+1) → ℝ} (_hH : Measurable H)
      (_hLip : ∀ y z, H y-H z ≤ L*∑ i, |y.val i-z.val i|)
      (hFin : (∫⁻ y, gibbsWeight q W H y ∂pinnedIncrementMeasure k) ≠ ∞),
      let r := gibbsIncrementRadius δ W L u
      let e := 2*((k+1:ℕ):ℝ)*Real.exp (-u)
      let a := 24*(W*C*(2*r)^2+L)/(δ*Real.sqrt W)
      2*r ≤ 1 →
        tvDist (pinnedRingGibbsProbabilityLaw k q W H hFin : Measure (RingIncrements (k+1)))
          (quadraticRingGaussianIncrementLaw q W k : Measure (RingIncrements (k+1))) ≤
          4*e+2*Real.sqrt (Real.exp (4*((k+1:ℕ):ℝ)*a^2)-1) := by
  obtain ⟨C,hC,hVL⟩ := exists_ringGibbsLogRatio_cube_abs_sub_le
  refine ⟨C,hC,?_⟩
  intro q δ W L u hq hδ hδ' hBulk hW hL hgap hu hSmall k hk H hH hLip hFin r e a hr
  let ℓ := k+1
  let P : Measure (RingIncrements ℓ) := pinnedRingGibbsProbabilityLaw k q W H hFin
  let Q : Measure (RingIncrements ℓ) := quadraticRingGaussianIncrementLaw q W k
  let U := ringGibbsLogRatio q W H
  let V := U ∘ ringIncrementClip r
  let R := Q.tilted V
  let A := incrementCube ℓ r
  let B := W*C*(2*r)^2+L
  let M := B*((ℓ:ℝ)*(2*r))
  let ν := Measure.pi (fun _ : Fin ℓ ↦ gaussianReal 0 1)
  have hℓ : 0 < ℓ := Nat.zero_lt_succ k
  have hr₀ : 0 ≤ r := by unfold r gibbsIncrementRadius; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have ha : 0 ≤ a := by unfold a; positivity
  have hA : MeasurableSet A := measurableSet_incrementCube _ _
  have hVm : Measurable V :=
    (measurable_ringGibbsLogRatio q W hH).comp (continuous_ringIncrementClip r).measurable
  have hLipV (x y : RingIncrements ℓ) : |V x-V y| ≤ 2*B*∑ i, |x.val i-y.val i| := by
    refine (hVL q W L (2*r) hq (by linarith) hW.le (by positivity) hr H hLip
      (ringIncrementClip r y) (ringIncrementClip r x)
      (ringIncrementClip_mem_cube hℓ hr₀ y) (ringIncrementClip_mem_cube hℓ hr₀ x)).trans ?_
    exact (mul_le_mul_of_nonneg_left (sum_abs_ringIncrementClip_sub_le hℓ r x y) hB).trans_eq (by ring)
  have hVBound (x : RingIncrements ℓ) : |V x| ≤ M := by
    have h0 : U 0 = 0 := by
      have hEnergy : periodicEnergy q (0:Fin ℓ → ℝ) = 0 := periodicEnergy_zero q ℓ
      change (-W*periodicEnergy q (0:Fin ℓ → ℝ)+H 0)-
        (-W*quadraticRingEnergy q (0:Fin ℓ → ℝ)+H 0) = 0
      simp [hEnergy,quadraticRingEnergy]
    have h0Cube (i : Fin ℓ) : |(0:RingIncrements ℓ).val i| ≤ 2*r := by
      change |(0:ℝ)| ≤ 2*r
      rw [abs_zero]
      positivity
    have h := hVL q W L (2*r) hq (by linarith) hW.le (by positivity) hr H hLip
      0 (ringIncrementClip r x) h0Cube (ringIncrementClip_mem_cube hℓ hr₀ x)
    change |V x-U 0| ≤ B*∑ i, |(ringIncrementClip r x).val i-(0:RingIncrements ℓ).val i| at h
    rw [h0,sub_zero] at h
    have hSum : (∑ i, |(ringIncrementClip r x).val i-(0:RingIncrements ℓ).val i|) ≤ (ℓ:ℝ)*(2*r) := by
      calc
        _ ≤ ∑ _ : Fin ℓ, 2*r := Finset.sum_le_sum fun i _ ↦ by
          change |(ringIncrementClip r x).val i-0| ≤ 2*r
          rw [sub_zero]
          exact ringIncrementClip_mem_cube hℓ hr₀ x i
        _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact h.trans (mul_le_mul_of_nonneg_left hSum hB)
  let _ : IsProbabilityMeasure Q := by unfold Q; infer_instance
  let _ : NeZero Q := ⟨IsProbabilityMeasure.ne_zero Q⟩
  have hRint : Integrable (fun x ↦ Real.exp (V x)) Q :=
    integrable_exp_of_measurable_abs_le hVm hVBound
  let _ : IsProbabilityMeasure R := isProbabilityMeasure_tilted hRint
  obtain ⟨T,hT,hQT,hLipT⟩ := exists_quadraticRingGaussianIncrementLaw_iid_map hq hδ hδ' hBulk hW k
  have hE :
      (∫ x, Real.exp (2*(V x-∫ y,V y ∂Q)) ∂Q) ≤ Real.exp (4*(ℓ:ℝ)*a^2) := by
    have hQeq : Q = ν.map T := hQT
    rw [hQeq,integral_map hT.aemeasurable hVm.aestronglyMeasurable]
    let m := ∫ y,V (T y) ∂ν
    have hG : Measurable (fun x ↦ Real.exp (2*(V x-m))) := ((hVm.sub_const m).const_mul (2:ℝ)).exp
    rw [integral_map hT.aemeasurable hG.aestronglyMeasurable]
    have hK (x y : Fin ℓ → ℝ) : |V (T x)-V (T y)| ≤ a*∑ i, |x i-y i| := by
      refine (hLipV (T x) (T y)).trans ((mul_le_mul_of_nonneg_left (hLipT x y) (by positivity)).trans_eq ?_)
      unfold a B
      ring
    have h := integral_exp_centered_gaussian_product_lipschitz_le ℓ (t:=2) ha (hVm.comp hT)
      (fun x ↦ hVBound (T x)) hK
    change (∫ x, Real.exp (2*(V (T x)-m)) ∂ν) ≤ _
    exact h.trans_eq (by congr 1; ring)
  have hRQ : tvDist R Q ≤ Real.sqrt (Real.exp (4*(ℓ:ℝ)*a^2)-1) :=
    tvDist_tilted_le_sqrt_centered_exp_secondMoment Q hVm hVBound hE
  have hP := toMeasure_pinnedRingGibbsProbabilityLaw_eq_tilt hq hδ hδ' hBulk hW hgap k hH hLip hFin
  have hU := (ringGibbsLogRatio_tilt_eq_density hq hδ hδ' hBulk hW hgap k hH hLip).1
  have hPR : tvDist P R ≤ 2*(P.real Aᶜ+R.real Aᶜ) := by
    change P = Q.tilted U at hP
    rw [hP]
    refine tvDist_tilts_le_of_eq_on Q hU hRint hA fun x hx ↦ ?_
    change U x = U (ringIncrementClip r x)
    rw [ringIncrementClip_eq_self hx]
  have hTailQ : Q.real Aᶜ ≤ e := by
    have h := measureReal_quadraticRingGaussianIncrementLaw_cube_compl_le hq hδ hδ' hBulk hW hr₀ k
    have hExp := Real.exp_le_exp.mpr (neg_le_neg (score_radius_gaussian_tail_exponent_le hδ hδ' hW hL hu))
    exact h.trans (mul_le_mul_of_nonneg_left hExp (by positivity))
  have hTailP : P.real Aᶜ ≤ e :=
    measureReal_pinnedRingGibbsProbabilityLaw_cube_compl_le hq hδ hδ' hBulk hW hL hgap hu hSmall k hk hH hLip hFin
  have hTailR : R.real Aᶜ-Q.real Aᶜ ≤ tvDist R Q/2 :=
    (le_abs_self _).trans (abs_probReal_sub_le_half_tvDist R Q hA.compl)
  change tvDist P Q ≤ _
  exact (tvDist_triangle P R Q).trans (by linarith only [hPR,hRQ,hTailP,hTailQ,hTailR])

end NHBandPoisson
