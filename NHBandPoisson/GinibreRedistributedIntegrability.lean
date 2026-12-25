module

public import NHBandPoisson.GinibreOutsideChartSourceCombination
public import Mathlib.MeasureTheory.Integral.Prod

/-! The redistributed Schur polynomial is integrable in its radial and
angular variables, so chart removal can be made inside the signed integral. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal NNReal ComplexOrder BigOperators Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k l m n : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "I" => J×F
local notation "P" => Fin (k*l)
local notation "R" => F⊕Fin m
local notation "Haar" => ComplexUnitary F
local notation "Ω" => (J→M)×(J→Haar)

theorem measurable_ginibreRingRedistributedIntegrand_pair (z : F→ℂ) (A : M)
    (Q : Matrix I F ℂ) (U : Matrix I P ℂ) :
    Measurable (fun x : Ω ↦ ginibreRingRedistributedIntegrand z A Q U x.1 x.2 n) := by
  let D := ginibreProjectedFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q U A
  let E (i : J) := Uᴴ*ginibreRingAmplitudeBlock i*U
  let B (i : J) := flagComplementCovariance (ginibreRingAmplitudeActive i) Q U
  let c := ginibreFactoredDeterminantPolynomial D z E B ginibreRingOrdinaryWeight n
  let f (x : Ω) (i : J) := x.1 i*(x.2 i).val
  let g (x : Ω) (i : J) := (x.2 i).valᴴ
  have hY (i : J) : Measurable (fun x : Ω ↦ (x.2 i).val) :=
    measurable_subtype_coe.comp ((measurable_pi_apply i).comp measurable_snd)
  have hf (i : J) : Measurable (fun x : Ω ↦ f x i) := by
    have hX := (measurable_pi_apply i).comp (measurable_fst : Measurable (Prod.fst : Ω→(J→M)))
    apply Measurable.of_eval_matrix
    intro a b
    simp only [f,Matrix.mul_apply]
    exact Finset.measurable_fun_sum _ fun j _ ↦
      (hX.eval_matrix (i:=a) (j:=j)).mul ((hY i).eval_matrix (i:=j) (j:=b))
  have hg (i : J) : Measurable (fun x : Ω ↦ g x i) := by
    apply Measurable.of_eval_matrix
    intro a b
    exact Complex.continuous_conj.measurable.comp ((hY i).eval_matrix (i:=b) (j:=a))
  have hV : Measurable (fun x : Ω ↦ ginibrePolarPolynomialValues (f x) (g x)) := by
    apply measurable_pi_iff.mpr
    rintro ⟨flag,i,a,b⟩
    cases flag
    · exact (hg i).eval_matrix (i:=a) (j:=b)
    · exact (hf i).eval_matrix (i:=a) (j:=b)
  have hEq : (fun x : Ω ↦ MvPolynomial.eval (ginibrePolarPolynomialValues (f x) (g x)) c)=
      fun x : Ω ↦ ginibreRingRedistributedIntegrand z A Q U x.1 x.2 n :=
    funext fun x ↦ eval_ginibreFactoredDeterminantPolynomial
      D z E B ginibreRingOrdinaryWeight n (f x) (g x)
  rw [← hEq]
  exact (MvPolynomial.continuous_eval c).measurable.comp hV

set_option maxHeartbeats 3000000 in
theorem integrable_ginibreRingRedistributedIntegrand_pair
    (hL : 3≤l+1) (hk : 0<k) (hn : 0<n)
    (d : R≃Site (k+n) (l+1)) (u : ComplexUnitary R)
    (Q : Matrix I F ℂ) (U : Matrix I P ℂ) (B : J→M) (hU : Uᴴ*U=1)
    (hB : ∀ i,(B i).PosDef ∧ B i*B i=schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i ∧
      ∀ a b,Q (i,a) b=B i a b) (z : F→ℂ) (A : M)
    {e δ qMax c ε : ℝ} (he : 0≤e) (he₁ : e≤1) (hz : ∀ j,‖z j‖≤e)
    (hδ : 0<δ) (heq : e^2≤qMax) (hc : 0<c) (hc' : c≤ginibreRingRadialAngularRate k δ qMax)
    (hε : 0<ε) (hε₁ : ε<1) (hCone : (k:ℝ)*(4*ε)≤1-(e^2+δ))
    (hPenalty : 2*(c*(n:ℝ)*(8*(k:ℝ)^2))≤ginibreWishartTwoSidedRate ε*((k+n:ℕ):ℝ)/2)
    (hWidth : 4*(2*ginibreRingSpecialDimension k l)≤k+n) :
    let W := ((k+n:ℕ):ℝ)
    let μ := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw W k k)
    let ν := Measure.pi (fun _ : J ↦ complexUnitaryHaar F)
    Integrable (fun x : Ω ↦ ginibreRingRedistributedIntegrand z A Q U x.1 x.2 n) (μ.prod ν) := by
  intro W μ ν
  let G (x : Ω) := ginibreRingRedistributedIntegrand z A Q U x.1 x.2 n
  have hG : Measurable G := measurable_ginibreRingRedistributedIntegrand_pair z A Q U
  let _ : IsProbabilityMeasure (ginibreScaledWishartLaw W k k) := by
    unfold ginibreScaledWishartLaw
    exact (Measure.isProbabilityMeasure_map_iff
      ((continuous_id.const_smul W⁻¹).measurable.aemeasurable)).mpr inferInstance
  let _ : IsProbabilityMeasure μ := by unfold μ; infer_instance
  let _ : IsProbabilityMeasure ν := by unfold ν; infer_instance
  refine ⟨hG.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm,lintegral_prod _ hG.norm.ennreal_ofReal.aemeasurable,
    lintegral_lintegral_swap hG.norm.ennreal_ofReal.aemeasurable]
  let K := ENNReal.ofReal (ginibreRingSpecialEnvelopeScale k l (e^2)
    (schurFlagRingSchurCost d (schurFlagUnitaryColumns u) A))
  let L := (ginibreAlignedWishartMass W (e^2) k n)^(l+1)
  let H := ginibreOutsideChartAngularRadialEnvelope k (l+1) (k+n)
    (2*ginibreRingSpecialDimension k l) (c*(n:ℝ)) ε 0
  have hFinite : K*L*H<⊤ := lt_top_iff_ne_top.mpr
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.pow_ne_top (ginibreAlignedWishartMass_ne_top _ _ _ _)))
      (ginibreOutsideChartAngularRadialEnvelope_ne_top _ _ _ _ _ _ _))
  refine lt_of_le_of_lt ?_ hFinite
  have h := lintegral_ginibreRingRedistributed_outside_le hL hk hn d u Q U B hU hB z A
    (δAngle:=0) he he₁ hz hδ heq hc hc' hε hε₁ hCone hPenalty hWidth
  have hAll (Y : J→Haar) :
      {X : J→M | ginibreShiftedRadialField (e^2) X∈ginibreRadialFieldFailure (e^2+δ) ∨
        Y∈ginibreAngularFieldFailure 0}=univ := by
    ext X
    simp only [mem_ofPred_eq,mem_univ,iff_true]
    exact Or.inr ⟨0,ginibreAngularStepEnergy_nonneg _⟩
  simp_rw [hAll,indicator_univ] at h
  simpa only [G,K,L,H,W,μ,ν,ginibreOutsideChartAngularRadialEnvelope,Nat.add_sub_cancel] using h

end NHBandPoisson
