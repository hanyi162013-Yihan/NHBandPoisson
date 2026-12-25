module

public import NHBandPoisson.CrossoverCompactBridgeInterpolatedPath
public import NHBandPoisson.GinibreCyclicGaugePrefixes

/-! The compact gauge changes each prefix by two endpoint factors,
and its maximum chordal size bounds the uniform path displacement. -/

@[expose] public noncomputable section

open Matrix Metric

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "E[" k "]" => EuclideanSpace ℂ (Fin k×Fin k)

theorem dist_crossoverLatticeInterpolatedPath_le_of_grid {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (l : ℕ) (x y : Fin (l+2)→E)
    {d : ℝ} (hd : 0≤d) (hGrid : ∀ i,dist (x i) (y i)≤d) :
    dist (crossoverLatticeInterpolatedPath l x) (crossoverLatticeInterpolatedPath l y)≤d := by
  apply (ContinuousMap.dist_le hd).mpr
  intro t
  let j := crossoverLatticeCell l t
  let a := (l+1:ℝ)*(t:ℝ)-(j.val:ℝ)
  have h := (crossoverLatticeCell_bounds l t).2
  have ha₀ : 0≤a := sub_nonneg.mpr h.1
  have ha₁ : a≤1 := by unfold a; linarith only [h.2]
  have hx := crossoverLatticeInterpolatedPath_in_cell l x j t h.1 h.2
  have hy := crossoverLatticeInterpolatedPath_in_cell l y j t h.1 h.2
  rw [hx,hy,dist_eq_norm]
  change ‖(1-a) • x j.castSucc+a • x j.succ-((1-a) • y j.castSucc+a • y j.succ)‖≤d
  rw [show (1-a) • x j.castSucc+a • x j.succ-((1-a) • y j.castSucc+a • y j.succ)=
      (1-a) • (x j.castSucc-y j.castSucc)+a • (x j.succ-y j.succ) by simp only [smul_sub]; abel]
  calc
    _ ≤ ‖(1-a) • (x j.castSucc-y j.castSucc)‖+‖a • (x j.succ-y j.succ)‖ := norm_add_le _ _
    _ = (1-a)*dist (x j.castSucc) (y j.castSucc)+a*dist (x j.succ) (y j.succ) := by
      rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ha₁),Real.norm_of_nonneg ha₀,
        ← dist_eq_norm,← dist_eq_norm]
    _ ≤ (1-a)*d+a*d := add_le_add (mul_le_mul_of_nonneg_left (hGrid _) (sub_nonneg.mpr ha₁))
      (mul_le_mul_of_nonneg_left (hGrid _) ha₀)
    _ = _ := by ring

theorem dist_crossoverCompactUnitaryEmbedding_gauge_le {k : ℕ} {x y a b : G[k]}
    (h : y=a*x*b⁻¹) :
    dist (crossoverCompactUnitaryEmbedding y) (crossoverCompactUnitaryEmbedding x)≤
      ginibreUnitaryChordalLength a+ginibreUnitaryChordalLength b := by
  have hEq : x⁻¹*y=(x⁻¹*a*(x⁻¹)⁻¹)*b⁻¹ := by rw [h,inv_inv]; group
  rw [dist_crossoverCompactUnitaryEmbedding,hEq]
  refine (ginibreUnitaryChordalLength_mul_le _ _).trans_eq ?_
  rw [ginibreUnitaryChordalLength_inv]
  unfold ginibreUnitaryChordalLength
  rw [ginibreAngularStepEnergy_conj]

private theorem ginibreGroupIntervalProduct_eq_prefix {G : Type*} [Group G] {m n : ℕ}
    (hm : m≤n) (x : Fin n→G) :
    ginibreGroupIntervalProduct x 0 m=ginibreOrderedFinProduct (x ∘ Fin.castLE hm) := by
  unfold ginibreGroupIntervalProduct
  rw [dite_eq_left hm]
  have he : ginibreIntervalSlice x 0 m hm=(x ∘ Fin.castLE hm) ∘ Fin.cast (Nat.sub_zero m) := by
    funext i
    apply congrArg x
    apply Fin.ext
    exact zero_add _
  rw [he,ginibreOrderedFinProduct_cast]

set_option maxHeartbeats 2800000 in
theorem dist_crossoverCompactBridgeInterpolatedPath_gauge_le {k l : ℕ}
    (x y c : Fin (l+1)→G[k]) {ε : ℝ} (hε : 0≤ε)
    (hc : ∀ i,ginibreUnitaryChordalLength (c i)≤ε)
    (hGauge : ∀ i,y i=c ((finRotate (l+1)).symm i)*x i*(c i)⁻¹) :
    dist (crossoverCompactBridgeInterpolatedPath l y) (crossoverCompactBridgeInterpolatedPath l x)≤2*ε := by
  apply dist_crossoverLatticeInterpolatedPath_le_of_grid l _ _ (by positivity)
  intro j
  have hm : j.val≤l+1 := Nat.le_of_lt_succ j.isLt
  have hPrefix : ginibreGroupIntervalProduct y 0 j.val=
      ginibreCyclicGaugeEndpoint c 0*ginibreGroupIntervalProduct x 0 j.val*(ginibreCyclicGaugeEndpoint c j.val)⁻¹ := by
    rw [ginibreGroupIntervalProduct_eq_prefix hm,ginibreGroupIntervalProduct_eq_prefix hm]
    have hY : y ∘ Fin.castLE hm = fun i : Fin j.val ↦
        c ((finRotate (l+1)).symm (Fin.castLE hm i))*x (Fin.castLE hm i)*(c (Fin.castLE hm i))⁻¹ :=
      funext fun i ↦ hGauge (Fin.castLE hm i)
    rw [hY]
    exact ginibreOrderedFinProduct_prefix_cyclicGauge hm x c
  unfold crossoverCompactBridgeGrid
  exact (dist_crossoverCompactUnitaryEmbedding_gauge_le hPrefix).trans
    ((add_le_add (hc _) (hc _)).trans_eq (by ring))

end NHBandPoisson
