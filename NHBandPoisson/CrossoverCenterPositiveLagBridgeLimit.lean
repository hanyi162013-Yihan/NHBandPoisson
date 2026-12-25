module

public import NHBandPoisson.CrossoverCenterPositiveLagGaussianGrid
public import NHBandPoisson.CrossoverCenterPositiveGaussianCentering

/-! The positive Hermitian mass contraction has the same limiting
mean on the terminally conditioned quadratic frame law. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "P[" k "]" => (Fin (k+1)×Fin (k+1))
local notation "M[" k "]" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "X[" k "]" => HermitianMatrixCoordinates (k+1)
local notation "Grid[" l "," k "]" => J[l]×P[k]→ℝ
local notation "Pair[" l "," k "]" => (Fin l→X[k])×(J[l]→X[k])
local notation "μ[" l "," k "]" => Measure.pi (fun _ : J[l]×P[k] ↦ gaussianReal 0 1)

theorem tendsto_integral_norm_of_integral_norm_sub
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)] (μ : ∀ n,Measure (Ω n))
    (A B : ∀ n,Ω n→ℂ) (c : ℂ) (hA : ∀ n,Measurable (A n))
    (hI : ∀ᶠ n in atTop,Integrable (fun x ↦ ‖A n x-B n x‖) (μ n))
    (hJ : ∀ᶠ n in atTop,Integrable (fun x ↦ ‖B n x-c‖) (μ n))
    (hD : Tendsto (fun n ↦ ∫ x, ‖A n x-B n x‖ ∂μ n) atTop (𝓝 0))
    (hB : Tendsto (fun n ↦ ∫ x, ‖B n x-c‖ ∂μ n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, ‖A n x-c‖ ∂μ n) atTop (𝓝 0) := by
  have h := hD.add hB
  rw [add_zero] at h
  refine squeeze_zero' (.of_forall fun n ↦ integral_nonneg (fun _ ↦ norm_nonneg _)) ?_ h
  filter_upwards [hI,hJ] with n hi hj
  have hBound (x : Ω n) : ‖A n x-c‖≤‖A n x-B n x‖+‖B n x-c‖ := by
    simpa only [dist_eq_norm] using dist_triangle (A n x) (B n x) c
  have hL : Integrable (fun x ↦ ‖A n x-c‖) (μ n) :=
    (hi.add hj).mono' ((hA n).sub_const c).norm.aestronglyMeasurable
      (.of_forall fun x ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hBound x)
  exact (integral_mono hL (hi.add hj) hBound).trans_eq (integral_add hi hj)

set_option maxHeartbeats 12500000 in
theorem tendsto_integral_norm_crossoverCenterUnrestrictedPositiveGaussianGrid
    (k : ℕ) (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (W : ℕ→ℝ) (hW : Tendsto W atTop atTop)
    {τ : ℝ} (hAspect : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/W n) atTop (𝓝 τ)) :
    let w n := crossoverScalarARWeight 0 (l n+1)
    let A n := crossoverSourceFilteredHermitian (Finset.range (l n+1)) (w n)
    Tendsto (fun n ↦ ∫ x, ‖(W n:ℂ)⁻¹*crossoverCenterHermitianPositiveLagCoefficient (A n x)-
      ((-3*τ*((k+1:ℕ):ℝ)^3/16:ℝ):ℂ)‖ ∂μ[l n,k]) atTop (𝓝 0) := by
  intro w A
  let c : ℂ := ((-3*τ*((k+1:ℕ):ℝ)^3/16:ℝ):ℂ)
  let v n := crossoverPinnedScalarFilter (l n+1) (w n)
  let B n := crossoverSourceFilteredHermitian (k:=k+1) (L:=l n+1) (Finset.range (l n+1)) (v n)
  let F (n : ℕ) (x : Grid[l n,k]) := (W n:ℂ)⁻¹*crossoverCenterHermitianPositiveLagCoefficient (A n x)
  let G (n : ℕ) (x : Grid[l n,k]) := (W n:ℂ)⁻¹*crossoverCenterHermitianPositiveLagCoefficient (B n x)
  obtain ⟨C,hC,H⟩ := exists_integral_norm_crossoverCenterPositiveGaussianCentering_le k
  have hFilter (n : ℕ) : (∑ j ∈ Finset.range (l n+1), |w n j|)≤12 := by
    simpa only [w,Nat.Ico_zero_eq_range,pow_zero,mul_one,one_pow,div_one] using
      sum_abs_crossoverScalarARWeight_tail_le (q:=0) (δ:=1) le_rfl zero_lt_one le_rfl
        (by norm_num) (Nat.succ_pos (l n)) (Nat.zero_le (l n+1))
  have hD : ∀ᶠ n in atTop, Integrable (fun x ↦ ‖F n x-G n x‖) μ[l n,k] ∧
      (∫ x, ‖F n x-G n x‖ ∂μ[l n,k])≤(W n)⁻¹*(C*12^2) := by
    filter_upwards [hl.eventually_ge_atTop 2,hW.eventually_gt_atTop 0] with n hn hWn
    have h := H (l n) (by omega) (w n)
    have hEq (x : Grid[l n,k]) : ‖F n x-G n x‖=(W n)⁻¹*
        ‖crossoverCenterHermitianPositiveLagCoefficient (A n x)-
          crossoverCenterHermitianPositiveLagCoefficient (B n x)‖ := by
      simp only [F,G,← mul_sub,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hWn.le]
    simp_rw [hEq]
    refine ⟨h.1.const_mul _,?_⟩
    rw [integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hWn.le)
    exact h.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (hFilter n) 2) hC)
  change Tendsto (fun n ↦ ∫ x, ‖F n x-c‖ ∂μ[l n,k]) atTop (𝓝 0)
  refine tendsto_integral_norm_of_integral_norm_sub (fun n ↦ μ[l n,k]) F G c
    (fun n ↦ (continuous_crossoverCenterPositiveGridCoefficient (w n) (W n)).measurable)
    (hD.mono fun _ hn ↦ hn.1) ?_ ?_
    (tendsto_integral_norm_crossoverCenterPinnedPositiveGaussianGrid k l hl W hW hAspect)
  · exact (hW.eventually_ge_atTop 0).mono fun n hn ↦
      ((integrable_crossoverCenterPositiveGridCoefficient (v n) hn).sub (integrable_const c)).norm
  · exact squeeze_zero' (.of_forall fun _ ↦ integral_nonneg (fun _ ↦ norm_nonneg _))
      (hD.mono fun _ hn ↦ hn.2) (by simpa using (tendsto_inv_atTop_zero.comp hW).mul_const (C*12^2))

set_option maxHeartbeats 15000000 in
theorem tendsto_integral_norm_crossoverCenterPositiveHermitianFrameBridge
    (k : ℕ) (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (W : ℕ→ℝ) (hW : Tendsto W atTop atTop)
    {τ : ℝ} (hAspect : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/W n) atTop (𝓝 τ)) :
    let ρ n := crossoverHierarchicalFrameCoupling (l n) 0 (W n) (k+1)
    let X (n : ℕ) (z : Pair[l n,k]) (i : J[l n]) := hermitianMatrixOfCoordinates
      (ginibreFrameCloseCoordinates z.1 i)
    Tendsto (fun n ↦ ∫ z, ‖crossoverCenterHermitianPositiveLagCoefficient (X n z)-
      ((-3*τ*((k+1:ℕ):ℝ)^3/16:ℝ):ℂ)‖ ∂ρ n) atTop (𝓝 0) := by
  intro ρ X
  let c : ℂ := ((-3*τ*((k+1:ℕ):ℝ)^3/16:ℝ):ℂ)
  let Y (n : ℕ) (z : Pair[l n,k]) (i : J[l n]) := hermitianMatrixOfCoordinates (z.2 i)
  let F (n : ℕ) (z : Pair[l n,k]) := crossoverCenterHermitianPositiveLagCoefficient (X n z)
  let G (n : ℕ) (z : Pair[l n,k]) := crossoverCenterHermitianPositiveLagCoefficient (Y n z)
  let w n := crossoverScalarARWeight 0 (l n+1)
  let A n := crossoverSourceFilteredHermitian (k:=k+1) (L:=l n+1) (Finset.range (l n+1)) (w n)
  let Q (n : ℕ) (x : Grid[l n,k]) := (W n:ℂ)⁻¹*crossoverCenterHermitianPositiveLagCoefficient (A n x)
  have hF (n : ℕ) : Measurable (F n) := by
    apply continuous_crossoverCenterHermitianPositiveLagCoefficient.measurable.comp
    exact measurable_pi_iff.mpr fun i ↦ (continuous_hermitianMatrixOfCoordinates _).measurable.comp
      (((measurable_pi_apply i).comp measurable_ginibreFrameCloseCoordinates).comp measurable_fst)
  have hG (n : ℕ) : Measurable (G n) := by
    apply continuous_crossoverCenterHermitianPositiveLagCoefficient.measurable.comp
    exact measurable_pi_iff.mpr fun i ↦ (continuous_hermitianMatrixOfCoordinates _).measurable.comp
      ((measurable_pi_apply i).comp measurable_snd)
  have hQ (n : ℕ) : Measurable (Q n) := (continuous_crossoverCenterPositiveGridCoefficient _ _).measurable
  have hLaw : ∀ᶠ n in atTop, (ρ n).map (G n)=(μ[l n,k]).map (Q n) := by
    filter_upwards [hl.eventually_ge_atTop 1,hW.eventually_gt_atTop 0] with n hn hWn
    let Z (z : Pair[l n,k]) (i : J[l n]) := Real.sqrt (W n) • Y n z i
    let V (y : J[l n]→M[k]) := (W n:ℂ)⁻¹*crossoverCenterHermitianPositiveLagCoefficient y
    have hZ (z : Pair[l n,k]) (i : J[l n]) :
        Z z i=hermitianMatrixOfCoordinates (Real.sqrt (W n) • z.2 i) :=
      ((hermitianMatrixOfCoordinatesLinear (k+1)).map_smul _ _).symm
    have hZm : Measurable Z :=
      measurable_pi_iff.mpr fun i ↦ by
        simp_rw [hZ]
        exact (continuous_hermitianMatrixOfCoordinates _).measurable.comp
          (((measurable_pi_apply i).comp measurable_snd).const_smul (Real.sqrt (W n)))
    have hAm : Measurable (A n) := measurable_pi_iff.mpr fun i ↦
      (continuous_crossoverSourceFilteredHermitian _ _ i).measurable
    have hV : Measurable V := measurable_const.mul continuous_crossoverCenterHermitianPositiveLagCoefficient.measurable
    have hGL : G n=V ∘ Z := by
      funext z
      change _=(W n:ℂ)⁻¹*crossoverCenterHermitianPositiveLagCoefficient
        (fun i ↦ Real.sqrt (W n) • Y n z i)
      rw [crossoverCenterHermitianPositiveLagCoefficient_smul,Real.sq_sqrt hWn.le,← mul_assoc,
        inv_mul_cancel₀ (by exact_mod_cast hWn.ne'),one_mul]
    have hM : (ρ n).map Z=(μ[l n,k]).map (A n) := by
      change (ρ n).map (fun z i ↦ Z z i)=(μ[l n,k]).map (A n)
      simp only [hZ]
      exact map_crossoverSource_standardizedUnrestrictedFrame_eq_FrobeniusFilter (k:=k)
        (q:=0) (δ:=1) le_rfl zero_lt_one le_rfl (by norm_num) hWn (by omega)
    rw [hGL,← Measure.map_map hV hZm,hM,Measure.map_map hV hAm]
    rfl
  have hJ : ∀ᶠ n in atTop, Integrable (fun z ↦ ‖G n z-c‖) (ρ n) := by
    filter_upwards [hLaw,hW.eventually_ge_atTop 0] with n hn hWn
    let f (z : ℂ) := ‖z-c‖
    have hf : Continuous f := (continuous_id.sub continuous_const).norm
    change Integrable (f ∘ G n) (ρ n)
    rw [← integrable_map_measure hf.measurable.aestronglyMeasurable (hG n).aemeasurable,
      hn,integrable_map_measure hf.measurable.aestronglyMeasurable (hQ n).aemeasurable]
    exact ((integrable_crossoverCenterPositiveGridCoefficient (w n) hWn).sub (integrable_const c)).norm
  have hT : Tendsto (fun n ↦ ∫ z, ‖G n z-c‖ ∂ρ n) atTop (𝓝 0) := by
    apply (tendsto_integral_norm_crossoverCenterUnrestrictedPositiveGaussianGrid k l hl W hW hAspect).congr'
    filter_upwards [hLaw] with n hn
    let f (z : ℂ) := ‖z-c‖
    have hf : Continuous f := (continuous_id.sub continuous_const).norm
    change (∫ x, f (Q n x) ∂μ[l n,k])=∫ z, f (G n z) ∂ρ n
    rw [← integral_map (hQ n).aemeasurable hf.measurable.aestronglyMeasurable,← hn,
      integral_map (hG n).aemeasurable hf.measurable.aestronglyMeasurable]
  obtain ⟨C,hC,H⟩ := exists_integral_norm_crossoverCenterPositiveLagCoupling_le k
    (δ:=1) zero_lt_one le_rfl
  have hD : ∀ᶠ n in atTop, Integrable (fun z ↦ ‖F n z-G n z‖) (ρ n) ∧
      (∫ z, ‖F n z-G n z‖ ∂ρ n)≤C*Real.sqrt ((l n:ℝ)+1)/W n := by
    filter_upwards [hl.eventually_ge_atTop 2,hW.eventually_gt_atTop 0] with n hn hWn
    exact H (l n) hn (q:=0) le_rfl (by norm_num) hWn
  have hL : Tendsto (fun n ↦ (l n:ℝ)+1) atTop atTop := by
    simpa only [Function.comp_def,Nat.cast_succ] using (tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun n ↦ Nat.le_succ (l n)) hl))
  have hRate : Tendsto (fun n ↦ C*Real.sqrt ((l n:ℝ)+1)/W n) atTop (𝓝 0) := by
    have h := (hAspect.mul (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hL))).const_mul C
    simp only [mul_zero] at h
    refine h.congr' (.of_forall fun n ↦ ?_)
    let s := Real.sqrt ((l n:ℝ)+1)
    have hs : 0<s := Real.sqrt_pos.mpr (by positivity)
    have hSq : s^2=((l n:ℝ)+1) := Real.sq_sqrt (by positivity)
    change C*(((l n+1:ℕ):ℝ)/W n*s⁻¹)=C*s/W n
    simp only [Nat.cast_add,Nat.cast_one]
    calc
      _ = C*(s^2*s⁻¹)/W n := by rw [hSq]; ring
      _ = _ := by rw [pow_two,mul_assoc,mul_inv_cancel₀ hs.ne',mul_one]
  exact tendsto_integral_norm_of_integral_norm_sub ρ F G c hF (hD.mono fun _ hn ↦ hn.1) hJ
    (squeeze_zero' (.of_forall fun _ ↦ integral_nonneg (fun _ ↦ norm_nonneg _))
      (hD.mono fun _ hn ↦ hn.2) hRate) hT

end NHBandPoisson
