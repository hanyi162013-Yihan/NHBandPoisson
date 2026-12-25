module

public import NHBandPoisson.CrossoverMatrixShearMeshLimit
public import NHBandPoisson.CrossoverBrownianMeshEndpoint

/-! Matrix terminal conditioning is stable at the fixed-mesh limit for
the cyclic complex row. The endpoint covariances converge as matrices. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Topology NNReal BigOperators Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "Y[" k "]" => Fin k×Fin 2
local notation "E[" k "]" => EuclideanSpace ℝ Y[k]
local notation "V[" k "]" => C(unitInterval,E[k])
local notation "D[" k "," n "]" => EuclideanSpace ℝ (Fin (n+1)×Y[k])

def crossoverBrownianFreeDriverLaw (t : ℝ) : ProbabilityMeasure P :=
  ((crossoverBrownianBridgePathLaw t).prod (crossoverGaussianEndpointLaw t)).map openBulkPathFromEndpoint

theorem isGaussian_crossoverBrownianFreeDriverLaw (t : ℝ) :
    IsGaussian (crossoverBrownianFreeDriverLaw t:Measure P) := by
  let T : P×ℝ→L[ℝ]P := ContinuousLinearMap.fst ℝ P ℝ+
    (ContinuousLinearMap.snd ℝ P ℝ).smulRight unitIntervalTime
  let μ : Measure P := crossoverBrownianBridgePathLaw t
  let ν := gaussianReal 0 t.toNNReal
  let _ : IsGaussian μ := isGaussian_crossoverBrownianBridgePathLaw t
  let _ : IsGaussian ν := by unfold ν; infer_instance
  unfold crossoverBrownianFreeDriverLaw
  rw [ProbabilityMeasure.toMeasure_map]
  change IsGaussian ((μ.prod ν).map T)
  infer_instance

set_option maxHeartbeats 4700000 in
def crossoverMatrixMeshLinearMap {A B J : Type*} [Fintype A] [Fintype B] [Fintype J]
    (a b : J→unitInterval) (w : J→Matrix A B ℝ) :
    (B→P) →L[ℝ] C(unitInterval,EuclideanSpace ℝ A) where
  toFun := crossoverMatrixMeshPath a b w
  map_add' := by
    intro f g
    ext t i
    simp only [crossoverMatrixMeshPath,crossoverWeightedMeshPath_apply,Pi.add_apply,
      ContinuousMap.coe_mk,PiLp.toLp_apply,ContinuousMap.add_apply,PiLp.add_apply,
      add_sub_add_comm,smul_eq_mul,mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro c f
    ext t i
    simp only [crossoverMatrixMeshPath,crossoverWeightedMeshPath_apply,Pi.smul_apply,
      ContinuousMap.coe_mk,PiLp.toLp_apply,ContinuousMap.smul_apply,PiLp.smul_apply,smul_eq_mul,
      ← mul_sub,RingHom.id_apply]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro d _
    ring
  cont := by
    have h : Continuous (fun f : B→P ↦ ((a,b,w),f)) := continuous_const.prodMk continuous_id
    exact continuous_crossoverMatrixMeshPath.comp h

theorem isGaussian_crossoverBrownianMatrixMeshLaw
    {A B J : Type*} [Fintype A] [Fintype B] [Fintype J] (t : ℝ)
    (a b : J→unitInterval) (w : J→Matrix A B ℝ) :
    IsGaussian (((ProbabilityMeasure.pi (fun _ : B ↦ crossoverBrownianFreeDriverLaw t)).map
      (crossoverMatrixMeshPath a b w)):Measure C(unitInterval,EuclideanSpace ℝ A)) := by
  let ρ := crossoverBrownianFreeDriverLaw t
  let μ := Measure.pi (fun _ : B ↦ (ρ:Measure P))
  let T := crossoverMatrixMeshLinearMap a b w
  let _ : IsGaussian (ρ:Measure P) := isGaussian_crossoverBrownianFreeDriverLaw t
  have hEval (i : B) : HasGaussianLaw (fun f : B→P ↦ f i) μ := by
    refine ⟨(measurable_pi_apply i).aemeasurable,?_⟩
    change IsGaussian (μ.map (Function.eval i))
    rw [(measurePreserving_eval (fun _ : B ↦ (ρ:Measure P)) i).map_eq]
    infer_instance
  have hI : iIndepFun (fun i (f : B→P) ↦ f i) μ :=
    iIndepFun_pi (X := fun _ : B ↦ id) (fun _ ↦ aemeasurable_id)
  have hG := hI.hasGaussianLaw hEval
  have hId : (fun (f : B→P) i ↦ f i)=id := rfl
  rw [hId] at hG
  let _ : IsGaussian μ := (Measure.map_id (μ:=μ)) ▸ hG.isGaussian_map
  rw [ProbabilityMeasure.toMeasure_map]
  change IsGaussian (μ.map T)
  infer_instance

set_option maxHeartbeats 9700000 in
theorem tendsto_crossoverCyclicComplexMatrixMeshProjectedLaw (k : ℕ)
    {J : Type*} [Fintype J]
    (q : ℕ→ℝ) {q₀ δ τ : ℝ} (hq₀ : 0≤q₀) (hq₀' : q₀<1) (hδ : 0<δ) (hδ' : δ≤1)
    (hq : ∀ n,0≤q n) (hBulk : ∀ n,q n≤1-δ) (hQL : Tendsto q atTop (𝓝 q₀))
    (l : ℕ→ℕ) (hL : Tendsto l atTop atTop)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n)
    (hτ : 0≤τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (a b : (n : ℕ)→J→Fin (l n+2)) (hab : ∀ n j,(a n j).val≤(b n j).val)
    (w : ℕ→J→Matrix Y[k] Y[k] ℝ) (a₀ b₀ : J→unitInterval) (w₀ : J→Matrix Y[k] Y[k] ℝ)
    (ha : Tendsto (fun n ↦ crossoverGridEndpoint (l n) ∘ a n) atTop (𝓝 a₀))
    (hb : Tendsto (fun n ↦ crossoverGridEndpoint (l n) ∘ b n) atTop (𝓝 b₀))
    (hw : Tendsto w atTop (𝓝 w₀)) :
    let t := 3*(τ/2)/(2*(1-q₀))
    let Q := (ProbabilityMeasure.pi (fun _ : Y[k] ↦ crossoverBrownianFreeDriverLaw t)).map
      (crossoverMatrixMeshPath a₀ b₀ w₀)
    let B (n : ℕ) (i : Fin (l n+1)) := ∑ j,if (a n j).val ≤ i.val ∧ i.val < (b n j).val
      then w n j else 0
    let Pn (n : ℕ) := observationLaw
      (multivariateGaussian (0:D[k,l n]) (crossoverCyclicProperComplexDriverCovariance k (l n) (q n) (W n)))
      (crossoverGaussianBlockPrefixPath (B n)).continuous.measurable
    IsUnit ((crossoverMatrixRowEndpointCrossMoment Q) 1).det →
    let A n := crossoverMatrixTerminalCoefficient (crossoverMatrixRowEndpointCrossMoment (Pn n))
    let A₀ := crossoverMatrixTerminalCoefficient (crossoverMatrixRowEndpointCrossMoment Q)
    Tendsto (fun n ↦ (Pn n).map (crossoverMatrixTerminalRegressionPath (A n))) atTop
      (𝓝 (Q.map (crossoverMatrixTerminalRegressionPath A₀))) ∧
    Tendsto (fun n ↦ (crossoverMatrixRowEndpointCrossMoment (Pn n)) 1) atTop
      (𝓝 ((crossoverMatrixRowEndpointCrossMoment Q) 1)) := by
  intro t Q B Pn hEnd A A₀
  have hWeak : Tendsto Pn atTop (𝓝 Q) :=
    tendsto_crossoverCyclicComplexMatrixMeshPathLaw k q hq₀ hq₀' hδ hδ' hq hBulk hQL l hL W hW
      hτ hRatio a b hab w a₀ b₀ w₀ ha hb hw
  let _ : IsGaussian (Q:Measure V[k]) := isGaussian_crossoverBrownianMatrixMeshLaw t a₀ b₀ w₀
  have hQ : Integrable (fun f : V[k] ↦ ‖f‖^2) (Q:Measure V[k]) :=
    (IsGaussian.memLp_two_id (μ:=(Q:Measure V[k]))).integrable_norm_pow (by decide : (2:ℕ)≠0)
  have hSecond : ∀ n, Integrable (fun f : V[k] ↦ ‖f‖^2) (Pn n:Measure V[k]) := by
    intro n
    let μ := multivariateGaussian (0:D[k,l n]) (crossoverCyclicProperComplexDriverCovariance k (l n) (q n) (W n))
    let T := crossoverGaussianBlockPrefixPath (B n)
    let _ : IsGaussian (Pn n:Measure V[k]) := (show (Pn n:Measure V[k])=μ.map T from rfl) ▸ inferInstance
    exact (IsGaussian.memLp_two_id (μ:=(Pn n:Measure V[k]))).integrable_norm_pow (by decide : (2:ℕ)≠0)
  obtain ⟨C,_,H⟩ := exists_integral_norm_crossoverGaussianBlockPrefixPath_fourth_le Y[k] Y[k]
  let c := 3/(2*min (2/3:ℝ) (2*δ))
  have hc : 0<c := by unfold c; positivity
  let M := (Fintype.card J:ℝ)*(‖w₀‖+1)
  have hM : 0≤M := by unfold M; positivity
  let σ := Real.sqrt (c*M^2*(τ+1)+1)
  have hσ : 0<σ := by unfold σ; positivity
  have hNorm : ∀ᶠ n in atTop, ‖w n‖<‖w₀‖+1 :=
    (continuous_norm.continuousAt.tendsto.comp hw).eventually_lt_const (by linarith)
  have hR : ∀ᶠ n in atTop,(l n+1:ℝ)/W n<τ+1 := hRatio.eventually_lt_const (by linarith)
  have hFour : ∀ᶠ n in atTop,Integrable (fun f : V[k] ↦ ‖f‖^4) (Pn n:Measure V[k]) ∧
      (∫ f : V[k],‖f‖^4 ∂(Pn n:Measure V[k]))≤C*σ^4 := by
    filter_upwards [hNorm,hR] with n hn hn'
    let v := (c/W n).toNNReal
    have hv : (v:ℝ)=c/W n := Real.coe_toNNReal _ (by positivity [hW n])
    have hv' : (v:ℝ)=3/(2*min (2/3:ℝ) (2*δ)*W n) := by rw [hv,div_div]
    obtain ⟨hS,hCov⟩ := crossoverCyclicProperComplexDriver_covariance_bounds k (l n) (hq n) hδ (hBulk n) (hW n)
    rw [← hv'] at hCov
    have hBound (i : Fin (l n+1)) (j s : Y[k]) : |B n i j s|≤M := by
      unfold B M
      rw [Matrix.sum_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _ : J, (‖w₀‖+1) := by
          apply Finset.sum_le_sum
          intro e _
          split_ifs
          · exact ((Matrix.norm_entry_le_entrywise_sup_norm (w n e) (i:=j) (j:=s)).trans (norm_le_pi_norm (w n) e)).trans hn.le
          · simp only [Matrix.zero_apply,abs_zero]
            positivity
        _ = _ := by simp; ring
    have hV : (v:ℝ)*M^2*((l n+1:ℕ):ℝ)≤σ^2 := by
      rw [hv,Nat.cast_succ,show c/W n*M^2*(l n+1:ℝ)=c*M^2*((l n+1:ℝ)/W n) by ring]
      unfold σ
      rw [Real.sq_sqrt (by positivity)]
      exact (mul_le_mul_of_nonneg_left hn'.le (by positivity)).trans (le_add_of_nonneg_right zero_le_one)
    have h := H hS hCov (B n) hM hBound hσ hV
    let T := crossoverGaussianBlockPrefixPath (B n)
    let μ := multivariateGaussian (0:D[k,l n]) (crossoverCyclicProperComplexDriverCovariance k (l n) (q n) (W n))
    let g (f : V[k]) := ‖f‖^4
    have hg : Continuous g := continuous_norm.pow 4
    change Integrable g (μ.map T) ∧ (∫ f,g f ∂μ.map T)≤C*σ^4
    rw [integrable_map_measure hg.aestronglyMeasurable T.continuous.measurable.aemeasurable,
      integral_map T.continuous.measurable.aemeasurable hg.aestronglyMeasurable]
    exact h
  refine ⟨tendsto_crossoverMatrixTerminalProjectedLaw_of_fourth_bound hWeak hQ
    (Eventually.of_forall hSecond) hFour hEnd,?_⟩
  exact (continuous_eval_const (1:unitInterval)).continuousAt.tendsto.comp
    (tendsto_crossoverMatrixRowEndpointCrossMoment_of_fourth_bound hWeak hQ
      (Eventually.of_forall hSecond) hFour)

end NHBandPoisson
