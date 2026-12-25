module

public import NHBandPoisson.RealGaussianQuadratureReciprocal
public import NHBandPoisson.PoissonSwitchBridgeSinePowerHankel
public import NHBandPoisson.FiniteIndependentRealSumWithShift
public import NHBandPoisson.IndependentGammaSeriesLaplace

/-! For any positive number of gamma components, positive Gaussian
quadrature matches the omitted mean and moments. -/

@[expose] public noncomputable section

open Function MeasureTheory Polynomial ProbabilityTheory Set

namespace NHBandPoisson.PlanarPoissonSample

abbrev poissonSwitchBridgeTailSineVariance (N k : ℕ) : ℝ := poissonSwitchBridgeSineVariance (N+k)

theorem poissonSwitchBridgeTailSineVariance_interior (N k : ℕ) :
    poissonSwitchBridgeTailSineVariance N k ∈ Ioo (0:ℝ) (2*poissonSwitchBridgeSineVariance N) := by
  have hN := poissonSwitchBridgeSineVariance_pos N
  have h := strictAnti_poissonSwitchBridgeSineVariance.antitone (Nat.le_add_right N k)
  exact ⟨poissonSwitchBridgeSineVariance_pos _, h.trans_lt (by linarith)⟩

theorem poissonSwitchBridgeTailSineVariance_injective (N : ℕ) : Injective (poissonSwitchBridgeTailSineVariance N) :=
  strictAnti_poissonSwitchBridgeSineVariance.injective.comp (fun _ _ h ↦ Nat.add_left_cancel h)

theorem summable_poissonSwitchBridgeTailSineVariance_sq (N : ℕ) : Summable (fun k ↦ (poissonSwitchBridgeTailSineVariance N k)^2) :=
  summable_poissonSwitchBridgeSineVariance_pow_tail (q:=2) (by decide) N

def poissonSwitchBridgeEnergyVarianceMoment (N : ℕ) : ℝ[X] →ₗ[ℝ] ℝ :=
  weightedPolynomialMoment (fun k ↦ ⟨(poissonSwitchBridgeTailSineVariance_interior N k).1.le,(poissonSwitchBridgeTailSineVariance_interior N k).2.le⟩)
    (summable_poissonSwitchBridgeTailSineVariance_sq N)

theorem poissonSwitchBridgeEnergyVarianceMoment_X_pow (N j : ℕ) :
    poissonSwitchBridgeEnergyVarianceMoment N (X^j) = poissonSwitchBridgeSineVariancePowerTail (j+2) N := by
  change (∑' k : ℕ, (poissonSwitchBridgeTailSineVariance N k)^2*(X^j : ℝ[X]).eval (poissonSwitchBridgeTailSineVariance N k)) = _
  apply tsum_congr
  intro k
  rw [eval_pow,eval_X,pow_add,mul_comm]

def poissonSwitchBridgeEnergyGammaQuadrature (N : ℕ) {d : ℕ} (hd : 0 < d) :
    RealPositiveGaussianQuadrature (poissonSwitchBridgeEnergyVarianceMoment N)
      0 (2*poissonSwitchBridgeSineVariance N) d :=
  Classical.choice <| nonempty_realPositiveGaussianQuadrature (by positivity [poissonSwitchBridgeSineVariance_pos N])
    (fun f hf hEval ↦ weightedPolynomialMoment_pos_of_nonneg
      (fun k ↦ ⟨(poissonSwitchBridgeTailSineVariance_interior N k).1.le,(poissonSwitchBridgeTailSineVariance_interior N k).2.le⟩)
      (summable_poissonSwitchBridgeTailSineVariance_sq N) (poissonSwitchBridgeTailSineVariance_injective N) (fun k ↦ pow_pos
        (poissonSwitchBridgeSineVariance_pos (N+k)) _) hf (fun k ↦ hEval _ (poissonSwitchBridgeTailSineVariance_interior N k))) hd

theorem poissonSwitchBridgeEnergyGammaQuadrature_moments (N : ℕ) {d j : ℕ} (hd : 0 < d) (hj : j < 2*d) :
    let Q := poissonSwitchBridgeEnergyGammaQuadrature N hd
    ∑ x ∈ Q.nodes, Q.weight x*x^j = poissonSwitchBridgeSineVariancePowerTail (j+2) N := by
  intro Q
  have h := Q.exactness (X^j) (by rw [degree_X_pow]; exact WithBot.coe_lt_coe.mpr hj)
  rw [poissonSwitchBridgeEnergyVarianceMoment_X_pow,eq_comm] at h
  simpa only [eval_pow,eval_X] using h

theorem poissonSwitchBridgeEnergyGammaQuadrature_moment_defect (N : ℕ) {d : ℕ} (hd : 0 < d) :
    let Q := poissonSwitchBridgeEnergyGammaQuadrature N hd
    let L := poissonSwitchBridgeEnergyVarianceMoment N
    poissonSwitchBridgeSineVariancePowerTail (2*d+2) N-(∑ x ∈ Q.nodes, Q.weight x*x^(2*d)) =
      L (Q.nodal*Q.nodal) ∧ 0 < L (Q.nodal*Q.nodal) := by
  intro Q L
  have h := Q.moment_defect_eq_square hd
  rw [poissonSwitchBridgeEnergyVarianceMoment_X_pow] at h
  exact ⟨h,weightedPolynomialMoment_mul_self_pos
    (fun k ↦ ⟨(poissonSwitchBridgeTailSineVariance_interior N k).1.le,(poissonSwitchBridgeTailSineVariance_interior N k).2.le⟩)
    (summable_poissonSwitchBridgeTailSineVariance_sq N) (poissonSwitchBridgeTailSineVariance_injective N)
    (fun k ↦ pow_pos (poissonSwitchBridgeSineVariance_pos (N+k)) _) Q.monic_nodal.ne_zero⟩

def poissonSwitchBridgeEnergyGammaQuadratureShift (N : ℕ) {d : ℕ} (hd : 0 < d) : ℝ :=
  let Q := poissonSwitchBridgeEnergyGammaQuadrature N hd
  poissonSwitchBridgeEnergyOmittedMean N-∑ x ∈ Q.nodes, Q.weight x/x

set_option maxHeartbeats 3500000 in
theorem poissonSwitchBridgeEnergyGammaQuadratureShift_pos (N : ℕ) {d : ℕ} (hd : 0 < d) :
    0 < poissonSwitchBridgeEnergyGammaQuadratureShift N hd := by
  let Q := poissonSwitchBridgeEnergyGammaQuadrature N hd
  let v := poissonSwitchBridgeTailSineVariance N
  let p := Q.nodal
  have hv (k : ℕ) : 0 < v k := (poissonSwitchBridgeTailSineVariance_interior N k).1
  have hRecip (k : ℕ) : (v k)^2/(v k-0) = v k := by
    rw [sub_zero,pow_two,mul_div_cancel_right₀ _ (hv k).ne']
  have hS : Summable (fun k ↦ (v k)^2/(v k-0)) := by
    simp_rw [hRecip]
    simpa only [pow_one] using summable_poissonSwitchBridgeSineVariance_pow_tail (q:=1) (by decide) N
  obtain ⟨hI,hEq⟩ := RealPositiveGaussianQuadrature.summable_and_reciprocal_defect_eq
    (poissonSwitchBridgeTailSineVariance_interior N) (summable_poissonSwitchBridgeTailSineVariance_sq N) hd Q (z:=(0:ℝ)) le_rfl hS
  change Summable (fun k ↦ (v k)^2*(p.eval (v k))^2/((p.eval 0)^2*(v k-0))) at hI
  have he : poissonSwitchBridgeEnergyGammaQuadratureShift N hd =
      ∑' k, (v k)^2*(p.eval (v k))^2/((p.eval 0)^2*(v k-0)) := by
    unfold poissonSwitchBridgeEnergyGammaQuadratureShift
    rw [poissonSwitchBridgeEnergyOmittedMean_eq_tsum]
    change (∑' k : ℕ, (v k)^2/(v k-0))-(∑ t ∈ Q.nodes, Q.weight t/(t-0)) =
      ∑' k, (v k)^2*(p.eval (v k))^2/((p.eval 0)^2*(v k-0)) at hEq
    simp_rw [hRecip,sub_zero] at hEq
    simpa only [sub_zero] using hEq
  rw [he]
  obtain ⟨k,hk⟩ := exists_polynomial_eval_ne_zero_of_injective (poissonSwitchBridgeTailSineVariance_injective N) Q.monic_nodal.ne_zero
  refine hI.tsum_pos (fun i ↦ by
    have h := hv i
    positivity) k ?_
  exact div_pos (mul_pos (pow_pos (hv k) _) (sq_pos_of_ne_zero hk))
    (mul_pos (sq_pos_of_ne_zero (Q.eval_nodal_ne_zero_of_le_left le_rfl))
      (by simpa only [sub_zero] using hv k))

abbrev PoissonSwitchBridgeEnergyGammaQuadratureNode (N : ℕ) {d : ℕ} (hd : 0 < d) :=
  ↥(poissonSwitchBridgeEnergyGammaQuadrature N hd).nodes

def poissonSwitchBridgeEnergyGammaQuadratureShape {N d : ℕ} {hd : 0 < d}
    (x : PoissonSwitchBridgeEnergyGammaQuadratureNode N hd) : ℝ :=
  (poissonSwitchBridgeEnergyGammaQuadrature N hd).weight x.val/(2*x.val^2)

def poissonSwitchBridgeEnergyGammaQuadratureScale {N d : ℕ} {hd : 0 < d}
    (x : PoissonSwitchBridgeEnergyGammaQuadratureNode N hd) : ℝ :=
  2*x.val

theorem poissonSwitchBridgeEnergyGammaQuadratureShape_pos {N d : ℕ} {hd : 0 < d}
    (x : PoissonSwitchBridgeEnergyGammaQuadratureNode N hd) :
    0 < poissonSwitchBridgeEnergyGammaQuadratureShape x := by
  have hx := ((poissonSwitchBridgeEnergyGammaQuadrature N hd).nodes_mem x.val x.property).1
  unfold poissonSwitchBridgeEnergyGammaQuadratureShape
  exact div_pos ((poissonSwitchBridgeEnergyGammaQuadrature N hd).weight_pos x.val x.property) (by positivity)

theorem poissonSwitchBridgeEnergyGammaQuadratureScale_pos {N d : ℕ} {hd : 0 < d}
    (x : PoissonSwitchBridgeEnergyGammaQuadratureNode N hd) :
    0 < poissonSwitchBridgeEnergyGammaQuadratureScale x :=
  mul_pos (by norm_num) ((poissonSwitchBridgeEnergyGammaQuadrature N hd).nodes_mem x.val x.property).1

def poissonSwitchBridgeEnergyGammaQuadratureRemainderLaw (N : ℕ) {d : ℕ} (hd : 0 < d) :
    ProbabilityMeasure ℝ :=
  finiteIndependentRealSumWithShiftLaw (poissonSwitchBridgeEnergyGammaQuadratureShift N hd)
    (fun x : PoissonSwitchBridgeEnergyGammaQuadratureNode N hd ↦
      gammaProbabilityMeasure (poissonSwitchBridgeEnergyGammaQuadratureShape x)
        (poissonSwitchBridgeEnergyGammaQuadratureScale x)
        (poissonSwitchBridgeEnergyGammaQuadratureShape_pos x) (poissonSwitchBridgeEnergyGammaQuadratureScale_pos x))

theorem ae_poissonSwitchBridgeEnergyGammaQuadratureRemainderLaw_nonneg (N : ℕ) {d : ℕ} (hd : 0 < d) :
    ∀ᵐ t ∂(poissonSwitchBridgeEnergyGammaQuadratureRemainderLaw N hd : Measure ℝ), 0 ≤ t :=
  ae_finiteIndependentRealSumWithShiftLaw_nonneg (poissonSwitchBridgeEnergyGammaQuadratureShift_pos N hd).le _
    (fun _ ↦ ae_realShapeGamma_nonneg _ _)

theorem poissonSwitchBridgeEnergyGammaQuadrature_parameters (N : ℕ) {d : ℕ} (hd : 0 < d) :
    let Q := poissonSwitchBridgeEnergyGammaQuadrature N hd
    let α := poissonSwitchBridgeEnergyGammaQuadratureShape (N:=N) (hd:=hd)
    let θ := poissonSwitchBridgeEnergyGammaQuadratureScale (N:=N) (hd:=hd)
    let δ := poissonSwitchBridgeEnergyGammaQuadratureShift N hd
    δ+(∑ x, α x*θ x) = poissonSwitchBridgeEnergyOmittedMean N ∧
      ∀ j < 2*d, (∑ x, α x*(θ x)^(j+2)) =
        (2:ℝ)^(j+1)*poissonSwitchBridgeSineVariancePowerTail (j+2) N := by
  intro Q α θ δ
  have hx (x : PoissonSwitchBridgeEnergyGammaQuadratureNode N hd) : 0 < x.val := (Q.nodes_mem _ x.property).1
  have h₁ (x : PoissonSwitchBridgeEnergyGammaQuadratureNode N hd) : α x*θ x = Q.weight x.val/x.val := by
    change Q.weight x.val/(2*x.val^2)*(2*x.val) = _
    field_simp [(hx x).ne']
  have h₂ (j : ℕ) (x : PoissonSwitchBridgeEnergyGammaQuadratureNode N hd) :
      α x*(θ x)^(j+2) = (2:ℝ)^(j+1)*(Q.weight x.val*(x.val)^j) := by
    change Q.weight x.val/(2*x.val^2)*(2*x.val)^(j+2) = _
    rw [mul_pow,pow_add x.val j 2,pow_succ (2:ℝ) (j+1)]
    field_simp [(hx x).ne']
  refine ⟨?_,?_⟩
  · simp_rw [h₁]
    rw [Q.nodes.sum_coe_sort (fun x ↦ Q.weight x/x)]
    unfold δ poissonSwitchBridgeEnergyGammaQuadratureShift
    ring
  · intro j hj
    simp_rw [h₂]
    rw [← Finset.mul_sum,Q.nodes.sum_coe_sort (fun x ↦ Q.weight x*x^j),
      poissonSwitchBridgeEnergyGammaQuadrature_moments N hd hj]

end NHBandPoisson.PlanarPoissonSample
