module

public import NHBandPoisson.CrossoverCompactWeylGap
public import NHBandPoisson.GinibreHeatProbability

/-! Long-time convergence of the compact heat factor, uniformly over the
unitary group. The Weyl gap gives the rate and a single determinant
mode gives a matching lower bound at the identity. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology BigOperators

namespace NHBandPoisson

local notation "U[" k "]" => ComplexUnitary (Fin k)

theorem ginibreWeylModeCharacter_trivialMode (k : ℕ) (u : U[k]) :
    ginibreWeylModeCharacter (ginibreWeylTrivialMode k) u=1 := by
  let H := complexUnitaryHaar (Fin k)
  let f := ginibreWeylModeCharacter (ginibreWeylTrivialMode k)
  have hC : Continuous f := continuous_ginibreWeylModeCharacter _
  have hI : Integrable f H := hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hB (x : U[k]) : ‖f x‖≤1 := by
    simpa only [f,ginibreWeylTrivialMode_dimension] using norm_ginibreWeylModeCharacter_le_dimension (ginibreWeylTrivialMode k) x
  let g (x : U[k]) := 1-(f x).re
  have hg : Continuous g := continuous_const.sub (Complex.continuous_re.comp hC)
  have hMean : ∫ x, f x ∂H = 1 := by simp [f,H,integral_ginibreWeylModeCharacter]
  have hG : ∫ x, g x ∂H = 0 := by
    unfold g
    have hir : Integrable (fun x ↦ (f x).re) H := hI.re
    rw [integral_sub (integrable_const (1:ℝ)) hir]
    have hr : (∫ x,(f x).re ∂H)=(∫ x,f x ∂H).re := integral_re hI
    rw [hr,hMean]
    simp [H]
  have hAE := (integral_eq_zero_iff_of_nonneg (fun x ↦ sub_nonneg.mpr ((Complex.re_le_norm _).trans (hB x)))
    (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hG
  have hAll : g=fun _ ↦ 0 := (hg.ae_eq_iff_eq H continuous_const).mp hAE
  have hRe : (f u).re=1 := by have := congrFun hAll u; dsimp only [g] at this; linarith
  have hSq := mul_self_le_mul_self (norm_nonneg _) (hB u)
  rw [← sq,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,hRe] at hSq
  exact Complex.ext hRe (by change (f u).im=0; nlinarith [sq_nonneg (f u).im])

theorem norm_ginibreUnitarySpectralHeat_sub_one_le {k : ℕ} {t : ℝ} (ht : 1≤t) :
    ‖ginibreUnitarySpectralHeat k t-1‖ ≤
      ginibreUnitarySpectralHeatPeak k 1*Real.exp (-((t-1)*(k:ℝ)/2)) := by
  classical
  let E := Real.exp (-((t-1)*(k:ℝ)/2))
  let B (a : GinibreWeylMode k) := ginibreWeylModeDimension a^2*Real.exp (-1*ginibreWeylModeEnergy a)
  let δ (a : GinibreWeylMode k) : C(U[k],ℂ) := if a=ginibreWeylTrivialMode k then 1 else 0
  have hδ : HasSum δ 1 := hasSum_ite_eq _ _
  have hB : Summable B := summable_ginibreWeylModeDimension_sq_mul_heat k 1 zero_lt_one
  have hPoint (a : GinibreWeylMode k) : ‖ginibreWeylHeatTerm t a-δ a‖≤B a*E := by
    by_cases ha : a=ginibreWeylTrivialMode k
    · subst a
      have hTriv : ginibreWeylHeatTerm t (ginibreWeylTrivialMode k)=1 := by
        ext u
        change ginibreWeylHeatCoefficient t _*ginibreWeylModeCharacter _ u=1
        simp [ginibreWeylHeatCoefficient,ginibreWeylModeCharacter_trivialMode,
          ginibreWeylTrivialMode_dimension,ginibreWeylTrivialMode_energy]
      simp only [δ,ite_true,hTriv,sub_self,norm_zero]
      dsimp [B,E]
      positivity
    · simp only [δ,ite_eq_right ha,sub_zero]
      refine (norm_ginibreWeylHeatTerm_le t a).trans ?_
      have hGap := mul_le_mul_of_nonneg_left (ginibreWeylModeEnergy_gap ha) (sub_nonneg.mpr ht)
      dsimp only [B,E]
      rw [mul_assoc,← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (sq_nonneg _)
  have hSum := ((summable_norm_ginibreWeylHeatTerm t (lt_of_lt_of_le zero_lt_one ht)).of_norm.hasSum.sub hδ)
  change ‖(∑' a, ginibreWeylHeatTerm t a)-(1:C(U[k],ℂ))‖≤_
  rw [← hSum.tsum_eq]
  have hNorm := (hB.mul_right E).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hPoint
  exact (norm_tsum_le_tsum_norm hNorm).trans ((hNorm.tsum_le_tsum hPoint (hB.mul_right E)).trans_eq
    (tsum_mul_right.trans rfl))

theorem tendsto_ginibreUnitarySpectralHeat_atTop {k : ℕ} (hk : 0<k) :
    Tendsto (ginibreUnitarySpectralHeat k) atTop (𝓝 1) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hShift : Tendsto (fun t : ℝ ↦ t-1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (b+1)] with x hx
    linarith
  have ht : Tendsto (fun t : ℝ ↦ (t-1)*(k:ℝ)/2) atTop atTop :=
    ((hShift.atTop_mul_const (by positivity : 0<(k:ℝ)))).atTop_div_const (by norm_num)
  have he := (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).const_mul (ginibreUnitarySpectralHeatPeak k 1)
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((eventually_ge_atTop (1:ℝ)).mono fun _ h ↦ norm_ginibreUnitarySpectralHeat_sub_one_le (k:=k) h)
  simpa only [Function.comp_def,mul_zero] using he

theorem exp_weylGap_le_ginibreUnitarySpectralHeatPeak_sub_one {k : ℕ} (hk : 0<k)
    {t : ℝ} (ht : 0<t) :
    Real.exp (-t*(k:ℝ)/2) ≤ ginibreUnitarySpectralHeatPeak k t-1 := by
  classical
  have hne : crossoverDeterminantMode k ≠ ginibreWeylTrivialMode k := by
    intro h
    have := congrArg (fun a : GinibreWeylMode k ↦ a.val ⟨0,hk⟩) h
    simp [crossoverDeterminantMode,ginibreWeylTrivialMode] at this
  have h := (summable_ginibreWeylModeDimension_sq_mul_heat k t ht).sum_le_tsum
    {crossoverDeterminantMode k,ginibreWeylTrivialMode k} (fun _ _ ↦ by positivity)
  simp only [Finset.sum_insert (by simpa using hne : crossoverDeterminantMode k ∉ {ginibreWeylTrivialMode k}),
    Finset.sum_singleton,ginibreWeylModeDimension_determinantMode,ginibreWeylTrivialMode_dimension,
    ginibreWeylModeEnergy_determinantMode,ginibreWeylTrivialMode_energy,one_pow,mul_zero,Real.exp_zero,one_mul,mul_div_assoc'] at h
  unfold ginibreUnitarySpectralHeatPeak
  linarith

end NHBandPoisson
