module

public import NHBandPoisson.CrossoverConeFreePathHeatTransition

/-! Splitting at an interior time gives a terminal heat transition
conditional on the entire rescaled cone prefix. -/

public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix.Norms.Elementwise ProbabilityTheory Topology

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "P[" k "]" => CrossoverPositiveCone k
local notation "Q[" k "]" => C(unitInterval,M[k])
local notation "X[" k "]" => C(unitInterval,Fin k → ℝ) × C(unitInterval,Fin k → Fin k → ℂ)

@[expose] def crossoverConeAffinePrefix (k : ℕ) (u : unitInterval) (p : Q[k]) : Q[k] :=
  p.comp (crossoverAffineTime 0 u (unitInterval.nonneg u))

theorem continuous_crossoverConeAffinePrefix (k : ℕ) (u : unitInterval) :
    Continuous (crossoverConeAffinePrefix k u) :=
  ContinuousMap.continuous_precomp (Z:=M[k]) (crossoverAffineTime 0 u (unitInterval.nonneg u))

theorem crossoverConeAffinePrefix_one (k : ℕ) (u : unitInterval) (p : Q[k]) :
    crossoverConeAffinePrefix k u p 1 = p u := by
  change p (crossoverAffineTime 0 u _ 1) = p u
  rw [crossoverAffineTime_one]

set_option maxHeartbeats 2400000 in
theorem map_crossoverFreeWeylConePathLaw_prefix_terminal_split {T : ℝ} (hT : 0<T)
    (k : ℕ) (u : unitInterval) (hu₀ : 0<u) (hu₁ : u<1) :
    let S := T*((u:ℝ)-0)
    let R := T*(1-(u:ℝ))
    let hS : 0<S := mul_pos hT (sub_pos.mpr hu₀)
    let hR : 0<R := mul_pos hT (sub_pos.mpr hu₁)
    let v (i : ℕ) := ((k:ℝ)-2*i)/4
    (crossoverFreeWeylConePathLaw hT k : Measure Q[k+1]).map
      (fun p ↦ (crossoverConeAffinePrefix (k+1) u p,p 1)) =
      ((crossoverFreeCholeskyState hS v k : Measure X[k+1]).prod
        (crossoverFreeCholeskyTerminalLaw hR v k : Measure M[k+1])).map
        (fun z ↦ (crossoverCholeskyConeReadout (k+1) z.1,((z.1.2 1:M[k+1])*z.2)*((z.1.2 1:M[k+1])*z.2)ᴴ)) := by
  intro S R hS hR v
  let A := crossoverCholeskyStateRebase (k+1) 0 (crossoverAffineTime 0 u hu₀.le)
  let B := crossoverCholeskyStateRebase (k+1) u (crossoverAffineTime u 1 hu₁.le)
  let E₁ (x : X[k+1]) : M[k+1] := x.2 1
  let E (p : Q[k+1]) := (crossoverConeAffinePrefix (k+1) u p,p 1)
  let F := crossoverCholeskyConeReadout (k+1)
  let Z (z : X[k+1] × X[k+1]) := (z.1,E₁ z.2)
  let J (p : X[k+1] × M[k+1]) := (F p.1,(E₁ p.1*p.2)*(E₁ p.1*p.2)ᴴ)
  let G (x : X[k+1]) := (A x,B x)
  let μ := (crossoverFreeCholeskyState hT v k : Measure X[k+1])
  let μL := (crossoverFreeCholeskyState hS v k : Measure X[k+1])
  let μR := (crossoverFreeCholeskyState hR v k : Measure X[k+1])
  have hE₁ : Continuous E₁ := (continuous_eval_const (1:unitInterval)).comp continuous_snd
  have hE : Measurable E := (continuous_crossoverConeAffinePrefix (k+1) u).measurable.prodMk
    (continuous_eval_const (1:unitInterval)).measurable
  have hF : Measurable F := (continuous_crossoverCholeskyConeReadout (k+1)).measurable
  have hG : Measurable G := ((continuous_crossoverCholeskyStateRebase (k+1) 0 _).prodMk
    (continuous_crossoverCholeskyStateRebase (k+1) u _)).measurable
  have hZ : Measurable Z := measurable_id.prodMap hE₁.measurable
  have hJ : Measurable J := by
    let m (p : X[k+1] × M[k+1]) : M[k+1] := E₁ p.1*p.2
    have hm : Continuous m := (hE₁.comp continuous_fst).matrix_mul continuous_snd
    exact (hF.comp measurable_fst).prodMk (hm.matrix_mul hm.matrix_conjTranspose).measurable
  have hCross : μ.map G = μL.prod μR := by
    simpa only [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod] using
      congrArg (fun p : ProbabilityMeasure (X[k+1] × X[k+1]) ↦ (p : Measure (X[k+1] × X[k+1])))
        (crossoverFreeCholeskyState_disjoint_affine_rebase hT v k 0 u u 1 hu₀ hu₁ le_rfl)
  have hMapA : μ.map A = μL := by
    change μ.map (Prod.fst ∘ G) = μL
    rw [← Measure.map_map measurable_fst hG,hCross,Measure.map_fst_prod]
    simp [μR]
  have hFixedA : ∀ᵐ x ∂μ, ∀ s, crossoverPositiveShearPathWeight (k+1) (A x,s) = (A x).2 s := by
    apply (ae_map_iff ((continuous_crossoverCholeskyStateRebase (k+1) 0 _).measurable.aemeasurable)
      (measurableSet_crossoverCholeskyState_fixed (k+1))).mp
    rw [hMapA]
    exact ae_crossoverFreeCholeskyState_fixed hS v k
  have hEq : E ∘ F =ᵐ[μ] J ∘ Z ∘ G := by
    filter_upwards [ae_crossoverFreeCholeskyState_fixed hT v k,
      ae_crossoverFreeCholeskyState_atIdentity hT v k,hFixedA] with x hx hInit hFix
    let W (s : unitInterval) : M[k+1] := crossoverPositiveShearPathWeight (k+1) (x,s)
    have hZero : W 0=1 := (hx 0).trans hInit.2
    have hUnit : IsUnit (W u).det := isUnit_det_crossoverPositiveShearPathWeight (k+1) (x,u)
    have hRebase (s : unitInterval) : (A x).2 s = W (crossoverAffineTime 0 u hu₀.le s) := by
      change (W 0)⁻¹*W (crossoverAffineTime 0 u hu₀.le s) = _
      rw [hZero,inv_one,Matrix.one_mul]
    have hA : F (A x) = crossoverConeAffinePrefix (k+1) u (F x) := by
      apply ContinuousMap.ext
      intro s
      change crossoverPositiveShearPathWeight (k+1) (A x,s) *
        (crossoverPositiveShearPathWeight (k+1) (A x,s))ᴴ =
        W (crossoverAffineTime 0 u hu₀.le s) * (W (crossoverAffineTime 0 u hu₀.le s))ᴴ
      rw [hFix,hRebase]
    have hEnd : E₁ (A x) = W u := by
      change (A x).2 1 = W u
      rw [hRebase,crossoverAffineTime_one]
    have hB : E₁ (A x)*E₁ (B x) = W 1 := by
      rw [hEnd]
      change W u*((W u)⁻¹*W (crossoverAffineTime u 1 hu₁.le 1)) = _
      rw [crossoverAffineTime_one,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hUnit,Matrix.one_mul]
    change (crossoverConeAffinePrefix (k+1) u (F x),W 1*(W 1)ᴴ) =
      (F (A x),(E₁ (A x)*E₁ (B x))*(E₁ (A x)*E₁ (B x))ᴴ)
    rw [hA,hB]
  change (μ.map F).map E = (μL.prod (μR.map E₁)).map J
  have hProd : μL.prod (μR.map E₁) = (μL.prod μR).map Z := by
    have h := Measure.map_prod_map μL μR measurable_id hE₁.measurable
    rw [Measure.map_id] at h
    exact h
  rw [hProd,← hCross,Measure.map_map hE hF,Measure.map_map hZ hG,Measure.map_map hJ (hZ.comp hG)]
  exact Measure.map_congr hEq

set_option maxHeartbeats 3100000 in
theorem lintegral_crossoverFreeWeylConePathLaw_prefix_terminal_heat {T : ℝ} (hT : 0<T)
    (k : ℕ) (u : unitInterval) (hu₀ : 0<u) (hu₁ : u<1)
    (f : Q[k+1] × M[k+1] → ℝ≥0∞) (hf : Measurable f) :
    let S := T*((u:ℝ)-0)
    let R := T*(1-(u:ℝ))
    let hS : 0<S := mul_pos hT (sub_pos.mpr hu₀)
    (∫⁻ p, f (crossoverConeAffinePrefix (k+1) u p,p 1)
      ∂(crossoverFreeWeylConePathLaw hT k : Measure Q[k+1])) =
      ∫⁻ p, ∫⁻ A, crossoverConeHeatTransitionDensity k R (crossoverPositiveConeLift (p 1)) A * f (p,A)
        ∂crossoverConeInvariantVolume k ∂(crossoverFreeWeylConePathLaw hS k : Measure Q[k+1]) := by
  intro S R hS
  let hR : 0<R := mul_pos hT (sub_pos.mpr hu₁)
  let v (i : ℕ) := ((k:ℝ)-2*i)/4
  let μ := (crossoverFreeCholeskyState hS v k : Measure X[k+1])
  let ν := (crossoverFreeCholeskyTerminalLaw hR v k : Measure M[k+1])
  let F := crossoverCholeskyConeReadout (k+1)
  let E₁ (x : X[k+1]) : M[k+1] := x.2 1
  let G (a : M[k+1]) := a*aᴴ
  let J (x : X[k+1] × M[k+1]) := (F x.1,G (E₁ x.1*x.2))
  let E (p : Q[k+1]) := (crossoverConeAffinePrefix (k+1) u p,p 1)
  let L (p : Q[k+1]) := crossoverPositiveConeLift (p 1)
  let H (x : Q[k+1] × M[k+1]) := crossoverConeHeatTransitionDensity k R (L x.1) x.2 * f x
  let g (p : Q[k+1]) := ∫⁻ A, H (p,A) ∂crossoverConeInvariantVolume k
  have hE : Measurable E := (continuous_crossoverConeAffinePrefix (k+1) u).measurable.prodMk
    (continuous_eval_const (1:unitInterval)).measurable
  have hF : Measurable F := (continuous_crossoverCholeskyConeReadout (k+1)).measurable
  have hE₁ : Continuous E₁ := (continuous_eval_const (1:unitInterval)).comp continuous_snd
  have hG : Measurable G := (continuous_id.matrix_mul continuous_id.matrix_conjTranspose).measurable
  have hJ : Measurable J := (hF.comp measurable_fst).prodMk
    (hG.comp ((hE₁.comp continuous_fst).matrix_mul continuous_snd).measurable)
  have hL : Measurable L := (measurable_crossoverPositiveConeLift (k+1)).comp
    (continuous_eval_const (1:unitInterval)).measurable
  let K := ((crossoverFreeWeylConeKernel R k).map (Subtype.val : P[k+1] → M[k+1])).comap L hL
  have hK (p : Q[k+1]) : (∫⁻ A, f (p,A) ∂K p) = g p := by
    unfold K
    rw [Kernel.comap_apply,Kernel.map_apply _ measurable_subtype_coe,
      map_val_crossoverFreeWeylConeKernel_eq_heatTransitionDensity hR k]
    exact lintegral_withDensity_eq_lintegral_mul _
      (measurable_crossoverConeHeatTransitionDensity k R (L p)) (hf.comp (measurable_const.prodMk measurable_id))
  have hg : Measurable g := by
    rw [← funext hK]
    exact hf.lintegral_kernel_prod_right'
  have hPair := map_crossoverFreeWeylConePathLaw_prefix_terminal_split hT k u hu₀ hu₁
  change (crossoverFreeWeylConePathLaw hT k : Measure Q[k+1]).map E = (μ.prod ν).map J at hPair
  change (∫⁻ p, f (E p) ∂(crossoverFreeWeylConePathLaw hT k : Measure Q[k+1])) =
    ∫⁻ p, g p ∂μ.map F
  rw [← lintegral_map hf hE,hPair,lintegral_map hf hJ,lintegral_map hg hF]
  change (∫⁻ x, (f ∘ J) x ∂μ.prod ν) = ∫⁻ x, g (F x) ∂μ
  rw [lintegral_prod _ (hf.comp hJ).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_crossoverFreeCholeskyState_fixed hS v k] with x hx
  let a := E₁ x
  have ha : IsUnit a := by
    apply (Matrix.isUnit_iff_isUnit_det a).mpr
    change IsUnit (Matrix.det (x.2 1 : M[k+1]))
    rw [← hx 1]
    exact isUnit_det_crossoverPositiveShearPathWeight (k+1) (x,1)
  have hFa : F x 1 = G a := by
    change crossoverPositiveShearPathWeight (k+1) (x,1) *
      (crossoverPositiveShearPathWeight (k+1) (x,1))ᴴ = _
    rw [hx 1]
  have hfₓ : Measurable (fun A ↦ f (F x,A)) := hf.comp (measurable_const.prodMk measurable_id)
  have hMap := map_crossoverFreeWeylConeKernel_gram_eq_of_isUnit hR k a ha
  change (crossoverFreeWeylConeKernel R k (crossoverPositiveConeLift (G a))).map Subtype.val =
    (crossoverFreeWeylConeTerminalLaw hR k : Measure M[k+1]).map (crossoverConeFactorCongruence a) at hMap
  rw [← hFa,map_val_crossoverFreeWeylConeKernel_eq_heatTransitionDensity hR k,
    crossoverFreeWeylConeTerminalLaw_eq_gram_map,ProbabilityMeasure.toMeasure_map] at hMap
  rw [← hK (F x)]
  unfold K
  rw [Kernel.comap_apply,Kernel.map_apply _ measurable_subtype_coe,
    map_val_crossoverFreeWeylConeKernel_eq_heatTransitionDensity hR k]
  change _ = ∫⁻ A, f (F x,A) ∂(crossoverConeInvariantVolume k).withDensity
    (crossoverConeHeatTransitionDensity k R (crossoverPositiveConeLift (F x 1)))
  rw [hMap,lintegral_map hfₓ (measurable_crossoverConeFactorCongruence a)]
  change _ = ∫⁻ b, ((fun A ↦ f (F x,A)) ∘ crossoverConeFactorCongruence a) b ∂ν.map G
  rw [lintegral_map (hfₓ.comp (measurable_crossoverConeFactorCongruence a)) hG]
  apply lintegral_congr
  intro b
  change f (F x,(a*b)*(a*b)ᴴ) = f (F x,(a*(b*bᴴ))*aᴴ)
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

end NHBandPoisson
