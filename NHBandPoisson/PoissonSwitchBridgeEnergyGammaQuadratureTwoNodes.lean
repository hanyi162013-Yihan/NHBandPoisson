module

public import NHBandPoisson.PoissonSwitchBridgeEnergyGammaQuadrature
public import NHBandPoisson.RealGaussianQuadratureUniqueNodal

/-! The degree-two orthogonal rule has the explicit two-gamma
nodes and weights obtained from the first four weighted moments. -/

@[expose] public noncomputable section

open Polynomial

namespace NHBandPoisson.PlanarPoissonSample

set_option maxHeartbeats 4800000 in
theorem poissonSwitchBridgeEnergyGammaQuadrature_two_nodes_and_weights (N : ℕ) :
    let Q := poissonSwitchBridgeEnergyGammaQuadrature N (by decide : 0 < 2)
    let x := poissonSwitchBridgeEnergyQuadratureNode N false
    let y := poissonSwitchBridgeEnergyQuadratureNode N true
    Q.nodes = {x,y} ∧ Q.weight x = poissonSwitchBridgeEnergyQuadratureWeight N false ∧
      Q.weight y = poissonSwitchBridgeEnergyQuadratureWeight N true := by
  classical
  intro Q x y
  let L := poissonSwitchBridgeEnergyVarianceMoment N
  let S (j : ℕ) := poissonSwitchBridgeSineVariancePowerTail j N
  let A := poissonSwitchBridgeEnergyQuadratureSlope N
  let B := poissonSwitchBridgeEnergyQuadratureConstant N
  let p : ℝ[X] := (X-C x)*(X-C y)
  obtain ⟨_,hx,hy,hFac⟩ := poissonSwitchBridgeEnergyQuadrature_nodes N
  have hxy : x < y := hx.trans hy
  have hp : p.Monic := (monic_X_sub_C x).mul (monic_X_sub_C y)
  have hpd : p.natDegree = 2 := by
    unfold p
    rw [natDegree_mul (monic_X_sub_C x).ne_zero (monic_X_sub_C y).ne_zero,natDegree_X_sub_C,natDegree_X_sub_C]
  have hpE : p = X^2-C A*X+C B := by
    apply Polynomial.funext
    intro t
    unfold p
    simp only [eval_mul,eval_sub,eval_C,eval_X,eval_add,eval_pow]
    exact (hFac t).symm
  have hCL (c : ℝ) (j : ℕ) : L (C c*X^j) = c*S (j+2) := by
    rw [← smul_eq_C_mul,map_smul,smul_eq_mul]
    exact congrArg (fun v : ℝ ↦ c*v) (poissonSwitchBridgeEnergyVarianceMoment_X_pow N j)
  have hP (j : ℕ) (hj : j < 2) : L (p*X^j) = 0 := by
    have hM : L (p*X^j) = S (j+4)-A*S (j+3)+B*S (j+2) := by
      rw [hpE,add_mul,sub_mul,mul_assoc,← pow_add,← pow_succ',map_add,map_sub,hCL,hCL]
      rw [show 2+j = j+2 by omega]
      change poissonSwitchBridgeEnergyVarianceMoment N (X^(j+2))-A*S (j+1+2)+B*S (j+2) = _
      rw [poissonSwitchBridgeEnergyVarianceMoment_X_pow]
    rw [hM]
    have hM₀ : S 4-A*S 3+B*S 2 = 0 := (poissonSwitchBridgeEnergyQuadrature_orthogonality N).1
    have hM₁ : S 5-A*S 4+B*S 3 = 0 := (poissonSwitchBridgeEnergyQuadrature_orthogonality N).2
    interval_cases j <;> assumption
  have hOrth (r : ℝ[X]) (hr : r.degree < (2:WithBot ℕ)) : L (p*r) = 0 := by
    by_cases hz : r = 0
    · rw [hz,mul_zero,map_zero]
    have hrd : r.natDegree < 2 := (natDegree_lt_iff_degree_lt hz).mpr hr
    rw [r.as_sum_range_C_mul_X_pow' hrd,Finset.mul_sum,map_sum]
    apply Finset.sum_eq_zero
    intro j hj
    rw [mul_left_comm,← smul_eq_C_mul,map_smul,hP j (Finset.mem_range.mp hj),smul_zero]
  have hn : Q.nodal = p := by
    refine Q.nodal_eq_of_monic_orthogonal (by decide) (fun r hr ↦ ?_) hp hpd hOrth
    exact weightedPolynomialMoment_mul_self_pos
      (fun k ↦ ⟨(poissonSwitchBridgeTailSineVariance_interior N k).1.le,
        (poissonSwitchBridgeTailSineVariance_interior N k).2.le⟩)
      (summable_poissonSwitchBridgeTailSineVariance_sq N) (poissonSwitchBridgeTailSineVariance_injective N)
      (fun k ↦ sq_pos_of_pos (poissonSwitchBridgeSineVariance_pos (N+k))) hr
  have hNodes : Q.nodes = {x,y} := by
    ext t
    rw [Q.mem_nodes_iff_eval_nodal_eq_zero,hn]
    unfold p
    simp only [eval_mul,eval_sub,eval_X,eval_C,mul_eq_zero,sub_eq_zero,Finset.mem_insert,Finset.mem_singleton]
  have h₀ : Q.weight x+Q.weight y = S 2 := by
    have h := poissonSwitchBridgeEnergyGammaQuadrature_moments N (d:=2) (j:=0) (by decide) (by decide)
    change (∑ t ∈ Q.nodes, Q.weight t*t^0) = S 2 at h
    rw [hNodes,Finset.sum_pair hxy.ne,pow_zero,mul_one,pow_zero,mul_one] at h
    exact h
  have h₁ : Q.weight x*x+Q.weight y*y = S 3 := by
    have h := poissonSwitchBridgeEnergyGammaQuadrature_moments N (d:=2) (j:=1) (by decide) (by decide)
    change (∑ t ∈ Q.nodes, Q.weight t*t^1) = S 3 at h
    rw [hNodes,Finset.sum_pair hxy.ne,pow_one,pow_one] at h
    exact h
  refine ⟨hNodes,?_,?_⟩
  · change Q.weight x = (y*S 2-S 3)/(y-x)
    apply (eq_div_iff (sub_ne_zero.mpr hxy.ne')).mpr
    linear_combination y*h₀-h₁
  · change Q.weight y = (S 3-x*S 2)/(y-x)
    apply (eq_div_iff (sub_ne_zero.mpr hxy.ne')).mpr
    linear_combination h₁-x*h₀

end NHBandPoisson.PlanarPoissonSample
