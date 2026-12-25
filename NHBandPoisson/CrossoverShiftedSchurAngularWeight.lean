module

public import NHBandPoisson.CrossoverSourceCompactRadialEnvelope
public import NHBandPoisson.CrossoverCriticalAngularEnergy
public import NHBandPoisson.GinibreWeightedAngularChart
public import NHBandPoisson.CompactPhaseCharacteristicComparison
public import NHBandPoisson.GinibreGramRadialIntegrability
public import NHBandPoisson.GinibreSpectralBridgeIntervalMoments

/-! The actual translated radial phase has a uniform square moment
under the nonlinear absolute angular likelihood. This supplies the
multiplier needed to insert the angular phase into the Schur integral. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal BigOperators

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "G" => ComplexUnitary F
local notation "J[" l "]" => Fin (l+1)
local notation "Y[" l "]" => J[l]→G

def crossoverSchurShiftedRadialExponent {l : ℕ} (a : ℂ) (d : F→ℂ) (W : ℝ) (U : Y[l]) : ℂ :=
  let σ := (Real.sqrt (W*(l+1:ℝ)))⁻¹
  ((W-k:ℝ):ℂ)*∑ i,
    ((ginibreRingRadialShift (fun j ↦ a+(σ:ℂ)*d j) U i).trace-
      (ginibreRingRadialShift (fun _ ↦ a) U i).trace)

theorem measurable_crossoverSchurShiftedRadialExponent {l : ℕ} (a : ℂ) (d : F→ℂ) (W : ℝ) :
    Measurable (crossoverSchurShiftedRadialExponent (l:=l) a d W) := by
  unfold crossoverSchurShiftedRadialExponent
  apply Measurable.const_mul
  apply Finset.measurable_fun_sum
  intro i _
  exact ((continuous_id.matrix_trace.measurable.comp (measurable_ginibreRingRadialShift _ i)).sub
    (continuous_id.matrix_trace.measurable.comp (measurable_ginibreRingRadialShift _ i)))

set_option maxHeartbeats 5500000 in
theorem exists_lintegral_sq_crossoverSchurShiftedAngularMultiplier_le
    (hk : 0<k) (d : F→ℂ) (hd : (Matrix.diagonal d).trace=0)
    {A B : ℝ} (hA : 0≤A) (hB : 0≤B) :
    ∃ δ>0, ∀ {Cₐ aₜ bₜ K : ℝ}, 0≤Cₐ → 0<aₜ → aₜ≤bₜ →
    ∃ t₀>0, ∃ C : ℝ≥0∞,C≠⊤ ∧
      ∀ {l : ℕ}, 3≤l+1 →
      ∀ {t : ℝ}, 0<t → t≤t₀ → aₜ≤(l+1:ℝ)*t → (l+1:ℝ)*t≤bₜ →
      ∀ (a : ℂ), ‖a‖≤A →
      ∀ (W : ℝ), 0<W → (k:ℝ)≤W → W*(Real.sqrt (W*(l+1:ℝ)))⁻¹≤B →
      ∀ {r : ℝ},0<r → ∀ v : Y[l]→ℝ, Measurable v →
      ∀ (ξ : Y[l]→J[l]→M), ∀ hξ : ∀ y i, (ξ y i).IsHermitian,
      (∀ y i,ginibreMatrixOperatorNorm (ξ y i)≤δ) →
      (∀ y,(∑ i,(ginibreMatrixOperatorNorm (ξ y i))^2)≤Cₐ*ginibreTotalStepEnergy y) →
      let γ (y : Y[l]) (i : J[l]) := ginibreHermitianExponential (ξ y i) (hξ y i)
      let ω := ginibreSpectralHeatBridge k t l
      let w := ginibreAngularAbsoluteLikelihood (ginibreAngularHeatCutoff r) v
      (∫⁻ y,(w y)^2 ∂ω)≤ENNReal.ofReal K →
      (∀ᵐ y ∂ω.restrict {y | ∀ i,ginibreAngularStepEnergy (y i)<r},ginibreOrderedFinProduct (γ y)=1) →
      ∀ ϕ : Y[l]→ℝ,
      let U (y : Y[l]) (i : J[l]) := ginibreGroupIntervalProduct (γ y) 0 i.val
      let F₀ (y : Y[l]) := compactPhaseCharacter 1 (ϕ y)*
        Complex.exp (crossoverSchurShiftedRadialExponent a d W (U y))
      (∫⁻ y,‖F₀ y‖ₑ^2 ∂ω.withDensity w)≤C := by
  obtain ⟨δ,M₀,hδ,hM₀,Hbound⟩ := exists_norm_crossoverSourceCompactRadialExponent_le hk d hd hA hB
  refine ⟨δ,hδ,?_⟩
  intro Cₐ aₜ bₜ K hCₐ haₜ hbₜ
  obtain ⟨t₀,H₀,ht₀,_hH₀,Hheat⟩ := exists_ginibreSpectralHeatBridge_total_energy_fixed_exp_le
    k hk haₜ hbₜ (A:=4*M₀*Cₐ) (by positivity)
  let C := ENNReal.ofReal (Real.exp (2*M₀))*
    ((ENNReal.ofReal H₀)^(1/2:ℝ)*(ENNReal.ofReal K)^(1/2:ℝ))
  have hC : C≠⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top))
  refine ⟨t₀,ht₀,C,hC,?_⟩
  intro l hL t ht hcut hLo hHi a ha W hW hWk hWscale r hr v hv ξ hξ hSmall hEn γ ω w hw hClosure ϕ U F₀
  have hwM : Measurable w := measurable_ginibreAngularAbsoluteLikelihood _ _
    (continuous_ginibreAngularHeatCutoff r).measurable hv
  have hClose : ∀ᵐ y ∂ω.withDensity w, ginibreOrderedFinProduct (γ y)=1 := by
    change ∀ᵐ y ∂ω.withDensity (ginibreAngularAbsoluteLikelihood (ginibreAngularHeatCutoff r) v),
      ginibreOrderedFinProduct (γ y)=1
    rw [ginibreAngularAbsoluteLikelihood_withDensity_eq_restrict ω hr v]
    exact (withDensity_absolutelyContinuous _ _).ae_le hClosure
  let f (y : Y[l]) := ENNReal.ofReal (Real.exp ((2*M₀*Cₐ)*ginibreTotalStepEnergy y))
  have hf : Measurable f := ((measurable_ginibreTotalStepEnergy k (l+1)).const_mul _).exp.ennreal_ofReal
  have hPoint : ∀ᵐ y ∂ω.withDensity w,
      ‖F₀ y‖ₑ^2≤ENNReal.ofReal (Real.exp (2*M₀))*f y := by
    filter_upwards [hClose] with y hy
    have hN : ‖crossoverSchurShiftedRadialExponent a d W (U y)‖≤
        M₀*(1+∑ i,(ginibreMatrixOperatorNorm (ξ y i))^2) :=
      Hbound l hL a ha (ξ y) (hξ y) (hSmall y) hy W hW hWk hWscale
    have hRe := (Complex.re_le_norm (crossoverSchurShiftedRadialExponent a d W (U y))).trans hN
    rw [← ofReal_norm,show ‖F₀ y‖=Real.exp (crossoverSchurShiftedRadialExponent a d W (U y)).re by
      simp only [F₀,norm_mul,norm_compactPhaseCharacter,Complex.norm_exp,one_mul],
      ← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul,Nat.cast_ofNat]
    unfold f
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left (hEn y) hM₀.le
    linarith only [hRe,h]
  have hF₂ : (∫⁻ y,(f y)^2 ∂ω)≤ENNReal.ofReal H₀ := by
    refine (lintegral_congr (fun y ↦ ?_)).trans_le (Hheat ht hcut l (by omega) hLo hHi)
    unfold f
    rw [← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  refine (lintegral_mono_ae hPoint).trans ?_
  rw [lintegral_const_mul _ hf,lintegral_withDensity_eq_lintegral_mul _ hwM hf]
  simp_rw [Pi.mul_apply,mul_comm (w _)]
  exact mul_le_mul' le_rfl ((ginibreLIntegral_mul_le_sq ω hf.aemeasurable hwM.aemeasurable).trans
    (mul_le_mul' (ENNReal.rpow_le_rpow hF₂ (by norm_num)) (ENNReal.rpow_le_rpow hw (by norm_num))))

end NHBandPoisson
