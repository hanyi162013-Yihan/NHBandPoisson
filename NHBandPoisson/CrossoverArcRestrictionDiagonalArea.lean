module

public import NHBandPoisson.CrossoverArcRestrictionAffineDiagonal
public import NHBandPoisson.CrossoverArcAffineGaussianMoment
public import NHBandPoisson.PinDiagonalChartDerivative

/-! The maximal diagonal charts cover every simple root. Summing
scalar Gaussian coarea over these charts bounds the marked root sum. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Polynomial Set
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {W l : ℕ}
local notation "I" => Site W l
local notation "M" => BandMatrix W l

set_option maxHeartbeats 2200000 in
theorem lintegral_crossoverArcRestriction_rootSum_le_diagonalCharts
    (hW : 0<W) (U V : Finset I) (hVU : V⊆U) (H η : I→ℂ) (ε s σ : ℂ)
    {D : Set ℂ} (hD : MeasurableSet D) (g : M × ℂ→ℝ≥0∞) (hg : Measurable g)
    (hZero : ∀ x : M × ℂ,x.2∉D → g x=0) {B : ℝ≥0∞}
    (hBound : ∀ (A : M) (u : ℂ) (i : I),
      let Y := crossoverArcRestrictionMatrix U V A H η ε s σ u
      let a (j : I) := (principalMinor Y j).det
      let p' := (crossoverArcRestrictionPencilPolynomial U V A H η ε s σ).derivative.eval u
      u∈D → p'≠0 → a i≠0 → (∀ j,‖a j‖≤‖a i‖) →
        ENNReal.ofReal (‖p'/a i‖^2)*g (A,u)≤B) :
    let S := ((6*(W:ℝ≥0))⁻¹)
    (∫⁻ A, (∑' u : crossoverArcSimpleRoots (crossoverArcRestrictionPencilPolynomial U V A H η ε s σ),
      g (A,u)) ∂matrixLaw W l)≤
      (Fintype.card I:ℝ≥0∞)*(ENNReal.ofReal (circularGaussianDensityReal S 0)*B*volume D) := by
  classical
  intro S
  let p (A : M) := crossoverArcRestrictionPencilPolynomial U V A H η ε s σ
  let Y (A : M) (u : ℂ) := crossoverArcRestrictionMatrix U V A H η ε s σ u
  let a (i : I) (x : M × ℂ) := (principalMinor (Y x.1 x.2) i).det
  let P (i : I) : Set (M × ℂ) := {x | x.2∈D ∧ a i x≠0 ∧ ∀ j,‖a j x‖≤‖a i x‖}
  let G (i : I) := (P i).indicator g
  let R (i : I) (A : M) := ∑' u : crossoverArcSimpleRoots (p A),G i (A,u)
  have hp (z : ℂ × M) : AnalyticAt ℂ (fun x : ℂ × M ↦ (p x.2).eval x.1) z := by
    let τ (x : ℂ × M) : ℂ × (M × (ℂ × ℂ)) := (x.1,(x.2,(s,σ)))
    have hτ : AnalyticAt ℂ τ z :=
      ((ContinuousLinearMap.fst ℂ ℂ M).analyticAt z).prod
        (((ContinuousLinearMap.snd ℂ ℂ M).analyticAt z).prod analyticAt_const)
    exact (analyticAt_eval_crossoverArcRestrictionPencil_joint U V hVU H η ε (τ z)).comp hτ
  have he (x : M × ℂ) (i : I) : a i x=(p (addPinDiagonal x.1 i 1)).eval x.2-(p x.1).eval x.2 := by
    unfold p
    rw [eval_crossoverArcRestrictionPencil_addPinDiagonal U V hVU]
    simp [a,Y]
  have hEval : Continuous (fun x : ℂ × M ↦ (p x.2).eval x.1) :=
    continuous_iff_continuousAt.mpr (fun z ↦ (hp z).continuousAt)
  have hPin (i : I) : Continuous (fun A : M ↦ addPinDiagonal A i 1) := continuous_id.add continuous_const
  have ha (i : I) : Measurable (a i) := by
    rw [show a i=(fun x ↦ (p (addPinDiagonal x.1 i 1)).eval x.2-(p x.1).eval x.2) from funext (fun x ↦ he x i)]
    exact (hEval.measurable.comp (measurable_snd.prodMk ((hPin i).measurable.comp measurable_fst))).sub
      (hEval.measurable.comp (measurable_snd.prodMk measurable_fst))
  have hP (i : I) : MeasurableSet (P i) := by
    refine (measurable_snd hD).inter ((measurableSet_eq_fun (ha i) measurable_const).compl.inter ?_)
    have hSet : {x : M × ℂ | ∀ j,‖a j x‖≤‖a i x‖}=
        ⋂ j : I,{x | ‖a j x‖≤‖a i x‖} := by ext x; simp
    exact (congrArg (fun S : Set (M × ℂ) ↦ MeasurableSet S) hSet).mpr
      (MeasurableSet.iInter (fun j : I ↦ measurableSet_le (ha j).norm (ha i).norm))
  have hG (i : I) : Measurable (G i) := hg.indicator (hP i)
  have hR (i : I) : Measurable (R i) := by
    have hBorel : BorelSpace M := inferInstance
    exact @measurable_crossoverArcSimpleRootSum M _ _ _ _ _ _ hBorel p hp _
      ((hG i).comp (measurable_snd.prodMk measurable_fst))
  have hCover (A : M) : (∑' u : crossoverArcSimpleRoots (p A),g (A,u))≤∑ i,R i A := by
    unfold R
    rw [← Summable.tsum_finsetSum (fun _ _ ↦ ENNReal.summable)]
    apply ENNReal.tsum_le_tsum
    intro u
    by_cases hu : (u:ℂ)∈D
    · obtain ⟨i,hi,hm⟩ := exists_max_crossoverArcRestriction_diagonalCofactor U V hVU A H η ε s σ u u.property.2
      have hPi : (A,(u:ℂ))∈P i := ⟨hu,hi,hm⟩
      exact (indicator_of_mem hPi g).symm.le.trans
        (Finset.single_le_sum (fun j _ ↦ zero_le (a:=G j (A,u))) (Finset.mem_univ i))
    · rw [hZero _ hu]
      exact zero_le
  have hS : 0<S := by
    have hW' : (0:ℝ≥0)<W := by exact_mod_cast hW
    exact inv_pos.mpr (by positivity)
  have hEach (i : I) : (∫⁻ A,R i A ∂matrixLaw W l)≤
      ENNReal.ofReal (circularGaussianDensityReal S 0)*B*volume D := by
    rw [lintegral_matrixLaw_crossoverArc_pinDiagonal i _ (hR i)]
    have hConst : (∫⁻ _y : RowOffPin (crossoverArcDiagonalCoordinate i)→ℂ,
        ENNReal.ofReal (circularGaussianDensityReal S 0)*B*volume D
          ∂Measure.pi (fun _ ↦ entryLaw W))=ENNReal.ofReal (circularGaussianDensityReal S 0)*B*volume D := by
      rw [lintegral_const,measure_univ,mul_one]
    refine (lintegral_mono (fun y ↦ ?_)).trans_eq hConst
    let p₀ := crossoverArcDiagonalCoordinate i
    let A₀ := assemble (insertPinnedRow p₀ (y,0))
    let A (d : ℂ) := addPinDiagonal A₀ i d
    let a₀ (z : ℂ) := a i (A₀,z)
    let b₀ (z : ℂ) := (p A₀).eval z
    let T (z : ℂ) := -b₀ z/a₀ z
    let L (d : ℂ) := {z : ℂ | z∈D ∧ a₀ z≠0 ∧ d*a₀ z+b₀ z=0 ∧
      d*deriv a₀ z+deriv b₀ z≠0}
    let F (x : ℂ × ℂ) := G i (A x.1,x.2)
    have hF : Measurable F := (hG i).comp
      (((continuous_addPinDiagonal A₀ i).measurable.comp measurable_fst).prodMk measurable_snd)
    have hb : AnalyticOnNhd ℂ b₀ univ := AnalyticOnNhd.eval_polynomial _
    have ha₀ : AnalyticOnNhd ℂ a₀ univ :=
      analyticOnNhd_crossoverArcRestriction_diagonalMinor U V hVU A₀ H η ε s σ i
    have hv (d z : ℂ) : (p (A d)).eval z=d*a₀ z+b₀ z :=
      eval_crossoverArcRestrictionPencil_addPinDiagonal U V hVU A₀ H η ε s σ z i d
    have hd (d z : ℂ) : (p (A d)).derivative.eval z=d*deriv a₀ z+deriv b₀ z := by
      rw [show deriv b₀ z=(p A₀).derivative.eval z from ((p A₀).hasDerivAt z).deriv]
      exact derivative_eval_crossoverArcRestrictionPencil_addPinDiagonal U V hVU A₀ H η ε s σ z i d
    have hA (d z : ℂ) : a i (A d,z)=a₀ z := by
      change (principalMinor (Y (A d) z) i).det=_
      unfold Y A
      rw [crossoverArcRestrictionMatrix_addPinDiagonal,principalMinor_addPinDiagonal]
    have hEq (d : ℂ) : R i (A d)=∑' z : L d,F (d,z) := by
      let H (z : ℂ) := F (d,z)
      change (∑' z : crossoverArcSimpleRoots (p (A d)),H z)=∑' z : L d,H z
      rw [tsum_subtype,tsum_subtype]
      apply tsum_congr
      intro z
      by_cases hz : z∈crossoverArcSimpleRoots (p (A d))
      · rw [indicator_of_mem hz]
        by_cases hZ : z∈L d
        · rw [indicator_of_mem hZ]
        · rw [indicator_of_notMem hZ]
          have hOut : (A d,z)∉P i := fun hPi ↦
            hZ ⟨hPi.1,(hA d z) ▸ hPi.2.1,(hv d z) ▸ hz.1,
              (hd d z) ▸ hz.2⟩
          exact indicator_of_notMem hOut g
      · have hZ : z∉L d := fun hzL ↦ hz ⟨(hv d z).trans hzL.2.2.1,
          fun h ↦ hzL.2.2.2 ((hd d z).symm.trans h)⟩
        rw [indicator_of_notMem hz,indicator_of_notMem hZ]
    have hJ (z : ℂ) (hz : z∈D) (ha' : a₀ z≠0) :
        ENNReal.ofReal (‖(T z*deriv a₀ z+deriv b₀ z)/a₀ z‖^2)*F (T z,z)≤B := by
      by_cases hPi : (A (T z),z)∈P i
      · by_cases hP' : (p (A (T z))).derivative.eval z≠0
        · unfold F G
          rw [indicator_of_mem hPi,← hd,← hA]
          exact hBound (A (T z)) z i hz hP' hPi.2.1 hPi.2.2
        · unfold Not at hP'
          have h0 : (p (A (T z))).derivative.eval z=0 := not_ne_iff.mp hP'
          rw [← hd,h0,zero_div,norm_zero,zero_pow (by decide : 2≠0),ENNReal.ofReal_zero,zero_mul]
          exact zero_le
      · have h0 : F (T z,z)=0 := indicator_of_notMem hPi g
        rw [h0,mul_zero]
        exact zero_le
    change (∫⁻ d,R i (A d) ∂entryLaw W)≤_
    simp_rw [hEq,entryLaw_eq_circularGaussian]
    exact lintegral_crossoverArc_weighted_affine_gaussian_root_le ha₀ hb hD F hF hS hJ
  calc
    _ ≤ ∫⁻ A,∑ i,R i A ∂matrixLaw W l := lintegral_mono hCover
    _ = ∑ i,∫⁻ A,R i A ∂matrixLaw W l := lintegral_finsetSum _ fun i _ ↦ hR i
    _ ≤ _ := (Finset.sum_le_sum (fun i _ ↦ hEach i)).trans_eq (by simp [nsmul_eq_mul])

end NHBandPoisson
