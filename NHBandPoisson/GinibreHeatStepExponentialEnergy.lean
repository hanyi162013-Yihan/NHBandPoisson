module

public import NHBandPoisson.GinibreHeatStepEstimates

/-! A small exponential of the heat-step chordal energy divided by
the step time has a uniform integral over the whole unitary group. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace NHBandPoisson

local notation "G[" j "]" => ComplexUnitary (Fin j)
local notation "H[" j "]" => complexUnitaryHaar (Fin j)

set_option maxHeartbeats 3500000 in
theorem exists_ginibreSpectralHeatStep_exponentialEnergy_le (k : ℕ) (hk : 0<k) :
    ∃ T a₀ C : ℝ, 0<T ∧ 0<a₀ ∧ 0<C ∧ ∀ t : ℝ, 0<t → t≤T →
      (∫⁻ u, ENNReal.ofReal (Real.exp (a₀*ginibreAngularStepEnergy u/t))
        ∂(H[k]).withDensity (ginibreSpectralHeatKernel k t))≤ENNReal.ofReal C := by
  obtain ⟨ε,D,hε,hD,hNear⟩ := exists_ginibreSpectralHeatStep_local_majorant k
  obtain ⟨T,E,b,hT,hE,hb,hExit⟩ := exists_ginibreSpectralHeatStep_exit_bound k ε hε
  obtain ⟨B,hB⟩ := (isCompact_univ : IsCompact (univ : Set G[k])).exists_bound_of_continuousOn
    (continuous_ginibreAngularStepEnergy (k:=k)).continuousOn
  let M := max 1 B
  have hM : 0<M := zero_lt_one.trans_le (le_max_left _ _)
  let a₀ := min (1/4) (b/(2*M))
  have ha₀ : 0<a₀ := lt_min (by norm_num) (by positivity)
  let p := (k:ℝ)^2/2
  let A := (20*(k:ℝ)^3)^(k*k)*Real.Gamma (p+1)
  have hA : 0<A := mul_pos (by positivity) (Real.Gamma_pos_of_pos (by unfold p; positivity))
  let C := D*A*4^p+E
  refine ⟨min T 1,a₀,C,lt_min hT zero_lt_one,ha₀,by unfold C; positivity,?_⟩
  intro t ht hSmall
  let ν := (H[k]).withDensity (ginibreSpectralHeatKernel k t)
  let g (u : G[k]) := ENNReal.ofReal (Real.exp (a₀*ginibreAngularStepEnergy u/t))
  let S : Set G[k] := {u | ginibreAngularStepEnergy u<ε}
  let f := S.indicator g
  have hS : MeasurableSet S := measurableSet_lt measurable_ginibreAngularStepEnergy measurable_const
  have hg : Measurable g :=
    ENNReal.measurable_ofReal.comp (((measurable_ginibreAngularStepEnergy.const_mul _).div_const _).exp)
  have hf : Measurable f := hg.indicator hS
  have hfC (u v : G[k]) : f (u*v*u⁻¹)=f v := by
    classical
    unfold f g Set.indicator
    simp only [S,mem_ofPred_eq,ginibreAngularStepEnergy_conj]
  have hfS (u : G[k]) (hu : ε≤ginibreAngularStepEnergy u) : f u=0 :=
    indicator_of_notMem (show u∉S from not_lt.mpr hu) _
  have hLoc := hNear t ht (hSmall.trans (min_le_right _ _)) f hf hfC hfS
  have hQ (u : G[k]) : f u*ginibreHaarAngularStep (1/(2*t)) u≤ginibreHaarAngularStep (1/(4*t)) u := by
    by_cases hu : u∈S
    · rw [show f u=g u from indicator_of_mem hu _]
      unfold g ginibreHaarAngularStep
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      let x := ginibreAngularStepEnergy u/t
      have hx : 0≤x := div_nonneg (ginibreAngularStepEnergy_nonneg u) ht.le
      have hA₁ : a₀*x≤(1/4)*x := mul_le_mul_of_nonneg_right (min_le_left _ _) hx
      have he₁ : a₀*ginibreAngularStepEnergy u/t=a₀*x := by unfold x; ring
      have he₂ : -(1/(2*t))*ginibreAngularStepEnergy u=-(1/2)*x := by unfold x; ring
      have he₃ : -(1/(4*t))*ginibreAngularStepEnergy u=-(1/4)*x := by unfold x; ring
      rw [he₁,he₂,he₃]
      linarith only [hA₁]
    · rw [show f u=0 from indicator_of_notMem hu _,zero_mul]
      exact zero_le
  have hIntNear : (∫⁻ u in S, g u ∂ν)≤ENNReal.ofReal (D*A*4^p) := by
    rw [← lintegral_indicator hS]
    apply hLoc.trans
    have he := lintegral_ginibreHaarAngularStep_le hk (t:=1/(4*t)) (by positivity)
    have he' := mul_le_mul' (le_refl (ENNReal.ofReal (D*t^(-p)))) ((lintegral_mono hQ).trans he)
    conv at he' =>
      rhs
      rw [show ((k*k:ℕ):ℝ)/2=p by unfold p; push_cast; ring]
    refine he'.trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have heq : (1/(4*t):ℝ)^(-p)=4^p*t^p := by
      rw [one_div,Real.inv_rpow (by positivity),← Real.rpow_neg (by positivity),neg_neg,
        Real.mul_rpow (by norm_num) ht.le]
    rw [heq,Real.rpow_neg ht.le]
    change D*(t^p)⁻¹*(A*(4^p*t^p))=_
    have hp : t^p≠0 := (Real.rpow_pos_of_pos ht _).ne'
    field_simp
  have hBH (u : G[k]) : ginibreAngularStepEnergy u≤M := by
    have he := (le_abs_self (ginibreAngularStepEnergy u)).trans
      (show |ginibreAngularStepEnergy u|≤B by simpa only [Real.norm_eq_abs] using hB u trivial)
    exact he.trans (le_max_right _ _)
  have hAB : a₀*M≤b/2 := by
    have he := mul_le_mul_of_nonneg_right (show a₀≤b/(2*M) from min_le_right _ _) hM.le
    exact he.trans_eq (by field_simp)
  have hIntFar : (∫⁻ u in Sᶜ, g u ∂ν)≤ENNReal.ofReal E := by
    have hPoint (u : G[k]) : g u≤ENNReal.ofReal (Real.exp (b/(2*t))) := by
      apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have he := div_le_div_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (hBH u) ha₀.le).trans hAB) ht.le
      exact he.trans_eq (by ring)
    have hTail : ν Sᶜ≤ENNReal.ofReal (E*Real.exp (-b/t)) := by
      have he : Sᶜ={u : G[k] | ε≤ginibreAngularStepEnergy u} := by ext u; simp [S,not_lt]
      rw [he]
      exact hExit t ht (hSmall.trans (min_le_left _ _))
    calc
      _ ≤ ∫⁻ _ in Sᶜ, ENNReal.ofReal (Real.exp (b/(2*t))) ∂ν := lintegral_mono hPoint
      _ = ENNReal.ofReal (Real.exp (b/(2*t)))*ν Sᶜ := by rw [lintegral_const,Measure.restrict_apply_univ]
      _ ≤ ENNReal.ofReal (Real.exp (b/(2*t)))*ENNReal.ofReal (E*Real.exp (-b/t)) :=
        mul_le_mul' le_rfl hTail
      _ = ENNReal.ofReal (E*Real.exp (-b/(2*t))) := by
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
        congr 1
        rw [← mul_left_comm E (Real.exp (b/(2*t))),← Real.exp_add]
        congr 2
        ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hE.le
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) (by positivity))))
  change (∫⁻ u, g u ∂ν)≤_
  rw [← lintegral_add_compl g hS]
  exact (add_le_add hIntNear hIntFar).trans_eq
    (by rw [← ENNReal.ofReal_add (by positivity) hE.le])

end NHBandPoisson
