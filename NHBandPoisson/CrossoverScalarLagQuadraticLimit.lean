module

public import NHBandPoisson.CrossoverScalarLagCovariance

/-! Fixed-lag quadratic averages of the pinned reference converge
in mean square, with a variance bound uniform over all cyclic lags. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology ProbabilityTheory

namespace NHBandPoisson

def crossoverScalarLagQuadraticAverage {L : ℕ} (w : ℕ → ℝ) (W : ℝ) (k : ℕ)
    (x : Fin L → ℝ) : ℝ :=
  let e := (finRotate L).symm
  let X := crossoverFilteredInnovation e (Finset.range L) w x
  (∑ i, X ((e^k) i)*X i)/W

theorem integral_sq_crossoverScalarLagQuadraticAverage_le {L : ℕ} [NeZero L] (w : ℕ → ℝ)
    (W : ℝ) (k : ℕ) :
    let M := ((L:ℝ)/W)*crossoverScalarFilterLagCovariance L w k
    let Y := crossoverScalarLagQuadraticAverage w W k
    let μ := Measure.pi (fun _ : Fin L ↦ gaussianReal 0 1)
    Integrable (fun x ↦ (Y x-M)^2) μ ∧
      (∫ x, (Y x-M)^2 ∂μ)≤((L:ℝ)/W^2)*crossoverCyclicMonomialVarianceBound 2*
        (∑ j ∈ Finset.range L, |w j|)^4 := by
  intro M Y μ
  let e := (finRotate L).symm
  let T := Finset.range L
  let X := crossoverFilteredInnovation e T w
  let a : Fin 2 → ℕ := ![k,0]
  let f := crossoverCenteredFilteredMonomial e T w a
  have hf (x : Fin L → ℝ) (i : Fin L) :
      f i x=X x ((e^k) i)*X x i-crossoverScalarFilterLagCovariance L w k := by
    unfold f
    rw [crossoverCenteredFilteredMonomial_eq_product_sub_mean,← integral_crossoverFilteredMonomial_eq_mean]
    simp only [Fin.prod_univ_two,show a 0=k from rfl,show a 1=0 from rfl,pow_zero,Equiv.Perm.one_apply]
    rw [show (∫ x, X x ((e^k) i)*X x i ∂μ)=_ from integral_crossoverFilteredScalar_lag w i k]
  have hEq (x : Fin L → ℝ) : Y x-M=(∑ i, f i x)/W := by
    unfold Y crossoverScalarLagQuadraticAverage
    simp only [hf,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,M,e,T,X]
    ring
  have hi : Integrable (fun x : Fin L → ℝ ↦ (∑ i, f i x)^2) μ := by
    have h := integrable_sq_crossoverCenteredFilteredPolynomialSum (Finset.univ : Finset Unit)
      e T w (fun _ ↦ a) (fun _ ↦ 1) Finset.univ
    simpa only [Finset.univ_unique,Finset.sum_singleton,one_mul] using h
  refine ⟨?_,?_⟩
  · simp_rw [hEq,div_pow,div_eq_mul_inv]
    exact hi.mul_const _
  · have h := integral_sq_crossoverCenteredFilteredPolynomialSum_le (Finset.univ : Finset Unit)
      e T w (fun _ ↦ a) (fun _ ↦ 1) Finset.univ
    simp only [Finset.univ_unique,Finset.sum_singleton,one_mul,abs_one] at h
    have hB : (∫ x, (∑ i, f i x)^2 ∂μ)≤(L:ℝ)*crossoverCyclicMonomialVarianceBound 2*
        (∑ j ∈ T, |w j|)^4 := by
      simpa only [Finset.card_univ,Fintype.card_fin,← pow_mul] using h
    simp_rw [hEq,div_pow,div_eq_mul_inv,integral_mul_const]
    exact (mul_le_mul_of_nonneg_right hB (inv_nonneg.mpr (sq_nonneg W))).trans_eq (by
      unfold T
      ring)

theorem tendsto_crossoverPinnedScalarLagQuadratic_mean_square
    {δ q₀ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (h₀ : 0≤q₀) (h₀' : q₀≤1-δ)
    (q W : ℕ → ℝ) (hq : Tendsto q atTop (𝓝 q₀))
    (hBulk : ∀ᶠ n in atTop, 0≤q n ∧ q n≤1-δ)
    (l : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hW : Tendsto W atTop atTop)
    (hAspect : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/W n) atTop (𝓝 τ)) (k : ℕ) :
    let L (n : ℕ) := l n+1
    let w (n : ℕ) := crossoverPinnedScalarFilter (L n) (crossoverScalarARWeight (q n) (L n))
    Tendsto (fun n ↦ ∫ x : Fin (L n) → ℝ,
      (crossoverScalarLagQuadraticAverage (w n) (W n) k x -
        τ*((crossoverScalarARParameter q₀)^k*crossoverScalarInfiniteVariance q₀))^2
        ∂Measure.pi (fun _ : Fin (L n) ↦ gaussianReal 0 1)) atTop (𝓝 0) := by
  intro L w
  let μ (n : ℕ) := Measure.pi (fun _ : Fin (L n) ↦ gaussianReal 0 1)
  let X (n : ℕ) := crossoverScalarLagQuadraticAverage (L:=L n) (w n) (W n) k
  let M (n : ℕ) := ((L n:ℝ)/W n)*crossoverScalarFilterLagCovariance (L n) (w n) k
  let M₀ := τ*((crossoverScalarARParameter q₀)^k*crossoverScalarInfiniteVariance q₀)
  let D (n : ℕ) := M n-M₀
  let P := 24/δ^2
  let C := crossoverCyclicMonomialVarianceBound 2*P^4
  have hP : 0≤P := by unfold P; positivity
  have hM : Tendsto M atTop (𝓝 M₀) := hAspect.mul
    (tendsto_crossoverScalarAR_pinned_lag_covariance hδ hδ₁ h₀ h₀' q hq hBulk l hl k)
  have hD : Tendsto (fun n ↦ (D n)^2) atTop (𝓝 0) := by
    simpa only [sub_self,zero_pow (by decide : (2:ℕ)≠0)] using (hM.sub_const M₀).pow 2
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
    have hW₀ : (∑ j ∈ Finset.range (L n), |w₀ j|)≤12/δ^2 := by
      simpa only [Nat.Ico_zero_eq_range,pow_zero,mul_one] using
        sum_abs_crossoverScalarARWeight_tail_le hB.1 hδ hδ₁ hB.2 (Nat.succ_pos _) (Nat.zero_le (L n))
    have hW₁ : (∑ j ∈ Finset.range (L n), |w n j|)≤P :=
      (sum_abs_crossoverPinnedScalarFilter_le (Nat.succ_pos _) w₀).trans
        ((mul_le_mul_of_nonneg_left hW₀ (by norm_num)).trans_eq (by unfold P; ring))
    let : NeZero (L n) := ⟨Nat.succ_ne_zero _⟩
    obtain ⟨hI,hV⟩ := integral_sq_crossoverScalarLagQuadraticAverage_le (L:=L n) (w n) (W n) k
    let F (x : Fin (L n) → ℝ) := 2*((X n x-M n)^2+(D n)^2)
    have hDom (x : Fin (L n) → ℝ) : (X n x-M₀)^2≤F x := by
      unfold F D
      nlinarith only [sq_nonneg (X n x-M n-(M n-M₀))]
    have hI' : Integrable (fun x ↦ (X n x-M n)^2) (μ n) := hI
    have hFI : Integrable F (μ n) := (hI'.add (integrable_const _)).const_mul _
    have hMeas : Measurable (X n) := by
      unfold X crossoverScalarLagQuadraticAverage crossoverFilteredInnovation
      fun_prop
    have hXI : Integrable (fun x ↦ (X n x-M₀)^2) (μ n) :=
      hFI.mono' ((hMeas.sub_const _).pow_const _).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hDom x)
    change (∫ x, (X n x-M₀)^2 ∂μ n)≤2*((L n:ℝ)/W n^2*C+(D n)^2)
    refine (integral_mono hXI hFI hDom).trans ?_
    unfold F
    rw [integral_const_mul,integral_add hI' (integrable_const _),integral_const,probReal_univ,one_smul]
    apply mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by norm_num)
    refine hV.trans ?_
    unfold C
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hW₁ 4)
      (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
        (crossoverCyclicMonomialVarianceBound_nonneg _))

end NHBandPoisson
