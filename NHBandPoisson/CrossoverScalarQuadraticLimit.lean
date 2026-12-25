module

public import NHBandPoisson.CrossoverScalarFilteredCovarianceLimit

/-! Quadratic averages of the pinned scalar reference have
deterministic limits. The same-site and adjacent terms account
for the quadratic term of the lower-order angular logarithm. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory WithLp
open scoped BigOperators Topology ProbabilityTheory

namespace NHBandPoisson

section Moments

variable {L : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin L)
local notation "μ" => Measure.pi (fun _ : Fin L ↦ gaussianReal 0 1)

theorem integral_crossoverFilteredScalar_mul (w : ℕ → ℝ) (i j : Fin L) :
    let e := (finRotate L).symm
    let X (x : Fin L → ℝ) := crossoverFilteredInnovation e (Finset.range L) w x
    (∫ x, X x i*X x j ∂μ) =
      covariance (crossoverScalarFilterDual w i) (crossoverScalarFilterDual w j) (stdGaussian E) := by
  intro e X
  let A := crossoverScalarFilterDual w i
  let B := crossoverScalarFilterDual w j
  have hA := IsGaussian.memLp_dual (stdGaussian E) A 2 (by norm_num)
  have hB := IsGaussian.memLp_dual (stdGaussian E) B 2 (by norm_num)
  have hCov := covariance_eq_sub hA hB
  change covariance A B (stdGaussian E) =
    (∫ x, A x*B x ∂stdGaussian E)-(∫ x, A x ∂stdGaussian E)*(∫ x, B x ∂stdGaussian E) at hCov
  rw [show (∫ x, A x ∂stdGaussian E)=0 from integral_crossoverScalarFilterDual w i,zero_mul,sub_zero,
    ← map_pi_eq_stdGaussian] at hCov
  rw [integral_map (PiLp.continuous_toLp 2 _).measurable.aemeasurable
    (by fun_prop : Continuous (fun x : E ↦ A x*B x)).aestronglyMeasurable] at hCov
  simpa only [A,B,crossoverScalarFilterDual_apply,ofLp_toLp,e,X,map_pi_eq_stdGaussian] using hCov.symm

theorem integral_crossoverFilteredScalar_sq (w : ℕ → ℝ) (i : Fin L) :
    let e := (finRotate L).symm
    let X (x : Fin L → ℝ) := crossoverFilteredInnovation e (Finset.range L) w x
    (∫ x, (X x i)^2 ∂μ) = crossoverScalarFilterVariance L w := by
  intro e X
  rw [show (∫ x, (X x i)^2 ∂μ)=(∫ x, X x i*X x i ∂μ) by simp only [pow_two]]
  rw [integral_crossoverFilteredScalar_mul w i i,
    covariance_self (crossoverScalarFilterDual w i).continuous.measurable.aemeasurable,
    variance_crossoverScalarFilterDual]

theorem integral_crossoverFilteredScalar_adjacent (w : ℕ → ℝ) (i : Fin L) :
    let e := (finRotate L).symm
    let X (x : Fin L → ℝ) := crossoverFilteredInnovation e (Finset.range L) w x
    (∫ x, X x (e i)*X x i ∂μ) = crossoverScalarFilterAdjacentCovariance L w := by
  intro e X
  exact (integral_crossoverFilteredScalar_mul w (e i) i).trans
    (covariance_crossoverScalarFilterDual_adjacent w i)

def crossoverScalarQuadraticAverage (w : ℕ → ℝ) (a b W : ℝ) (x : Fin L → ℝ) : ℝ :=
  let e := (finRotate L).symm
  let X := crossoverFilteredInnovation e (Finset.range L) w x
  (∑ i, (a*(X i)^2+b*X (e i)*X i))/W

theorem integral_sq_crossoverScalarQuadraticAverage_le (w : ℕ → ℝ) (a b W : ℝ) :
    let M := ((L:ℝ)/W)*(a*crossoverScalarFilterVariance L w+b*crossoverScalarFilterAdjacentCovariance L w)
    let X := crossoverScalarQuadraticAverage (L:=L) w a b W
    Integrable (fun x ↦ (X x-M)^2) μ ∧
      (∫ x, (X x-M)^2 ∂μ) ≤
        ((L:ℝ)/W^2)*crossoverCyclicMonomialVarianceBound 2*
          ((|a|+|b|)*(∑ j ∈ Finset.range L, |w j|)^2)^2 := by
  intro M X
  let e := (finRotate L).symm
  let S := Finset.range L
  let u := crossoverFilteredInnovation e S w
  let c : Fin 2 → ℝ := ![a,b]
  let A : Fin 2 → Fin 2 → ℕ := ![![0,0],![1,0]]
  let f := crossoverCenteredFilteredMonomial (d:=2) e S w
  let v := crossoverScalarFilterVariance L w
  let h := crossoverScalarFilterAdjacentCovariance L w
  have h₀ (i : Fin L) (x : Fin L → ℝ) : f (A 0) i x=(u x i)^2-v := by
    rw [show f=crossoverCenteredFilteredMonomial e S w from rfl,
      crossoverCenteredFilteredMonomial_eq_product_sub_mean,← integral_crossoverFilteredMonomial_eq_mean]
    simp only [Fin.prod_univ_two,show A 0 0=0 from rfl,show A 0 1=0 from rfl,
      pow_zero,Equiv.Perm.one_apply,← pow_two]
    have hInt : (∫ z, (u z i)^2 ∂μ)=v := integral_crossoverFilteredScalar_sq w i
    change (u x i)^2-(∫ z, (u z i)^2 ∂μ) = _
    rw [hInt]
  have h₁ (i : Fin L) (x : Fin L → ℝ) : f (A 1) i x=u x (e i)*u x i-h := by
    rw [show f=crossoverCenteredFilteredMonomial e S w from rfl,
      crossoverCenteredFilteredMonomial_eq_product_sub_mean,← integral_crossoverFilteredMonomial_eq_mean]
    simp only [Fin.prod_univ_two,show A 1 0=1 from rfl,show A 1 1=0 from rfl,
      pow_zero,pow_one,Equiv.Perm.one_apply]
    have hInt : (∫ z, u z (e i)*u z i ∂μ)=h := integral_crossoverFilteredScalar_adjacent w i
    change u x (e i)*u x i-(∫ z, u z (e i)*u z i ∂μ) = _
    rw [hInt]
  let Y (x : Fin L → ℝ) := ∑ k, c k*(∑ i, f (A k) i x)
  have hEq (x : Fin L → ℝ) : X x-M=Y x/W := by
    unfold X M Y crossoverScalarQuadraticAverage
    simp only [Fin.sum_univ_two,show c 0=a from rfl,show c 1=b from rfl,h₀,h₁,
      Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
    change _ = (a*((∑ i, (u x i)^2)-(L:ℝ)*v)+b*((∑ i, u x (e i)*u x i)-(L:ℝ)*h))/W
    ring
  have hY : Integrable (fun x ↦ (Y x)^2) μ :=
    integrable_sq_crossoverCenteredFilteredPolynomialSum Finset.univ e S w A c Finset.univ
  have hi : Integrable (fun x ↦ (X x-M)^2) μ := by
    simp_rw [hEq,div_pow,div_eq_mul_inv]
    exact hY.mul_const _
  refine ⟨hi,?_⟩
  simp_rw [hEq,div_pow,div_eq_mul_inv,integral_mul_const]
  have hb := integral_sq_crossoverCenteredFilteredPolynomialSum_le Finset.univ e S w A c Finset.univ
  have hb' : (∫ x, (Y x)^2 ∂μ) ≤
      (L:ℝ)*crossoverCyclicMonomialVarianceBound 2*((|a|+|b|)*(∑ j ∈ S, |w j|)^2)^2 := by
    convert hb using 1
    simp only [Fin.sum_univ_two,show c 0=a from rfl,show c 1=b from rfl,Finset.card_univ,Fintype.card_fin]
  refine (mul_le_mul_of_nonneg_right hb' (inv_nonneg.mpr (sq_nonneg W))).trans_eq ?_
  ring

end Moments

theorem tendsto_crossoverPinnedScalarQuadratic_mean_square
    {δ q₀ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (h₀ : 0≤q₀) (h₀' : q₀≤1-δ)
    (q W : ℕ → ℝ) (hq : Tendsto q atTop (𝓝 q₀))
    (hBulk : ∀ᶠ n in atTop, 0≤q n ∧ q n≤1-δ)
    (l : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hW : Tendsto W atTop atTop)
    (hAspect : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/W n) atTop (𝓝 τ)) (a b : ℝ) :
    let L (n : ℕ) := l n+1
    let w (n : ℕ) := crossoverPinnedScalarFilter (L n) (crossoverScalarARWeight (q n) (L n))
    let V := crossoverScalarInfiniteVariance q₀
    Tendsto (fun n ↦ ∫ x : Fin (L n) → ℝ,
      (crossoverScalarQuadraticAverage (w n) a b (W n) x - τ*(a*V+b*(crossoverScalarARParameter q₀*V)))^2
        ∂Measure.pi (fun _ : Fin (L n) ↦ gaussianReal 0 1)) atTop (𝓝 0) := by
  intro L w V
  let A (n : ℕ) := (L n:ℝ)/W n
  let μ (n : ℕ) := Measure.pi (fun _ : Fin (L n) ↦ gaussianReal 0 1)
  let X (n : ℕ) := crossoverScalarQuadraticAverage (L:=L n) (w n) a b (W n)
  let M (n : ℕ) := A n*(a*crossoverScalarFilterVariance (L n) (w n)+b*crossoverScalarFilterAdjacentCovariance (L n) (w n))
  let M₀ := τ*(a*V+b*(crossoverScalarARParameter q₀*V))
  let P := 24/δ^2
  let C := crossoverCyclicMonomialVarianceBound 2*((|a|+|b|)*P^2)^2
  have hP : 0≤P := by unfold P; positivity
  obtain ⟨hv,hc⟩ := tendsto_crossoverScalarAR_pinned_covariance hδ hδ₁ h₀ h₀' q hq hBulk l hl
  have hM : Tendsto M atTop (𝓝 M₀) := hAspect.mul ((hv.const_mul a).add (hc.const_mul b))
  have hD := (hM.sub_const M₀).pow 2
  simp only [sub_self,zero_pow (by decide : (2:ℕ)≠0)] at hD
  have hR := hAspect.mul (tendsto_inv_atTop_zero.comp hW)
  have hRate : Tendsto (fun n ↦ (L n:ℝ)/W n^2) atTop (𝓝 0) := by
    rw [mul_zero] at hR
    apply hR.congr
    intro n
    change ((L n:ℝ)/W n)*(W n)⁻¹ = (L n:ℝ)/W n^2
    simp only [div_eq_mul_inv,mul_assoc]
    ring
  have hUpper := ((hRate.mul_const C).add hD).const_mul 2
  simp only [zero_mul,zero_add,mul_zero] at hUpper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper ?_ ?_
  · exact Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  · filter_upwards [hBulk] with n hB
    let w₀ := crossoverScalarARWeight (q n) (L n)
    have hp (n : ℕ) : 0<L n := Nat.succ_pos _
    have hW₀ : (∑ j ∈ Finset.range (L n), |w₀ j|)≤12/δ^2 := by
      simpa only [Nat.Ico_zero_eq_range,pow_zero,mul_one] using
        sum_abs_crossoverScalarARWeight_tail_le hB.1 hδ hδ₁ hB.2 (hp n) (Nat.zero_le (L n))
    have hW₁ : (∑ j ∈ Finset.range (L n), |w n j|)≤P :=
      (sum_abs_crossoverPinnedScalarFilter_le (hp n) w₀).trans
        ((mul_le_mul_of_nonneg_left hW₀ (by norm_num)).trans_eq (by unfold P; ring))
    obtain ⟨hI,hV⟩ := integral_sq_crossoverScalarQuadraticAverage_le (w n) a b (W n)
    let D := M n-M₀
    let F (x : Fin (L n) → ℝ) := 2*((X n x-M n)^2+D^2)
    have hDom (x : Fin (L n) → ℝ) : (X n x-M₀)^2≤F x := by
      unfold F D
      nlinarith only [sq_nonneg (X n x-M n-(M n-M₀))]
    have hI' : Integrable (fun x ↦ (X n x-M n)^2) (μ n) := hI
    have hFI : Integrable F (μ n) := (hI'.add (integrable_const _)).const_mul _
    have hMeas : Measurable (X n) := by
      unfold X crossoverScalarQuadraticAverage crossoverFilteredInnovation
      fun_prop
    have hXI : Integrable (fun x ↦ (X n x-M₀)^2) (μ n) :=
      hFI.mono' ((hMeas.sub_const _).pow_const _).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hDom x)
    change (∫ x, (X n x-M₀)^2 ∂μ n) ≤ 2*((L n:ℝ)/W n^2*C+D^2)
    refine (integral_mono hXI hFI hDom).trans ?_
    unfold F
    have hSum : (∫ x, (X n x-M n)^2+D^2 ∂μ n) =
        (∫ x, (X n x-M n)^2 ∂μ n)+(∫ _ : Fin (L n) → ℝ, D^2 ∂μ n) :=
      integral_add hI' (integrable_const _)
    rw [integral_const_mul,hSum,integral_const,probReal_univ,one_smul]
    apply mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by norm_num)
    refine hV.trans ?_
    unfold C
    rw [← mul_assoc]
    gcongr
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
      (crossoverCyclicMonomialVarianceBound_nonneg _)

end NHBandPoisson
