module

public import NHBandPoisson.CrossoverCenterAngularDeterminantExpansion
public import NHBandPoisson.CrossoverProbabilityMeanConvergence

/-! A vanishing cubic remainder transfers the angular quadratic limit
to the determinant with its linear phase removed. -/

@[expose] public noncomputable section

open Matrix Filter MeasureTheory Set
open scoped Kronecker Topology

namespace NHBandPoisson

variable {k l : ℕ}

def crossoverCenterAngularDeterminantPhaseRemoved (Y : Fin (l+1)→Matrix (Fin k) (Fin k) ℂ) : ℂ :=
  let V (i : Fin (l+1)) := ginibreMatrixExponential ((-Complex.I) • Y i)
  let A := ginibreFlatAugmentedSiteEdge (l+1) 0 ⊗ₖ (1:Matrix (Fin k × Fin k) (Fin k × Fin k) ℂ)
  let D := crossoverLocalGaugedAugmented (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) V 0
  let B := crossoverCenterAngularEdgePerturbation (fun i ↦ (-Complex.I) • Y i)
  D.det/(A.det*Complex.exp ((A⁻¹*B).trace))

def crossoverCenterAngularQuadraticCoefficient (Y : Fin (l+1)→Matrix (Fin k) (Fin k) ℂ) : ℂ :=
  let A := ginibreFlatAugmentedSiteEdge (l+1) 0 ⊗ₖ (1:Matrix (Fin k × Fin k) (Fin k × Fin k) ℂ)
  crossoverEdgeTraceLogCoefficient A
    (crossoverCenterAngularEdgePerturbation (fun i ↦ (-Complex.I) • Y i))
    (crossoverCenterAngularEdgePerturbation (fun i ↦ (-(1/2):ℂ) • Y i^2))

set_option maxHeartbeats 6600000 in
theorem tendsto_measureReal_crossoverCenterAngularDeterminantPhaseRemoved
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (k : ℕ) (hk : 0<k) (l : ℕ → ℕ) (Y : ∀ n, Ω n→Fin (l n+1)→Matrix (Fin k) (Fin k) ℂ)
    (ρ : ℕ → ℝ) (hρ : Tendsto ρ atTop (𝓝 0)) (hρ₀ : ∀ᶠ n in atTop, 0≤ρ n)
    (hClip : Tendsto (fun n ↦ (μ n).real {x | ∃ i, ρ n<ginibreMatrixOperatorNorm (Y n x i)}) atTop (𝓝 0))
    (hRem : ∀ s>0, Tendsto (fun n ↦ (μ n).real
      {x | s<ρ n*∑ i, ginibreMatrixOperatorNorm (Y n x i)^2}) atTop (𝓝 0))
    (c : ℂ) (hQ : ∀ s>0, Tendsto (fun n ↦ (μ n).real
      {x | s<‖crossoverCenterAngularQuadraticCoefficient (Y n x)-c‖}) atTop (𝓝 0)) :
    ∀ e>0, Tendsto (fun n ↦ (μ n).real
      {x | e<‖crossoverCenterAngularDeterminantPhaseRemoved (Y n x)-Complex.exp c‖}) atTop (𝓝 0) := by
  intro e he
  obtain ⟨C,ε,hC,hε,H⟩ := exists_crossoverCenterAngularDeterminant_quadratic_error k hk
  obtain ⟨s,hs,hExp⟩ := Metric.continuousAt_iff.mp Complex.continuous_exp.continuousAt e he
  let A (n : ℕ) := {x : Ω n | ∃ i, ρ n<ginibreMatrixOperatorNorm (Y n x i)}
  let B (n : ℕ) := {x : Ω n | s/3/(C+1)<ρ n*∑ i, ginibreMatrixOperatorNorm (Y n x i)^2}
  let D (n : ℕ) := {x : Ω n | s/3<‖crossoverCenterAngularQuadraticCoefficient (Y n x)-c‖}
  have hCB : 0<C+1 := by linarith
  have hB := hRem (s/3/(C+1)) (by positivity)
  have hD := hQ (s/3) (by positivity)
  have hLim : Tendsto (fun n ↦ (μ n).real (A n)+(μ n).real (B n)+(μ n).real (D n)) atTop (𝓝 0) := by
    simpa only [zero_add] using (hClip.add hB).add hD
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ hLim
  filter_upwards [hρ.eventually_le_const hε,hρ₀] with n hn hnn
  calc
    _ ≤ (μ n).real ((A n∪B n)∪D n) := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro x hx
      by_contra hOutside
      have hGood (i : Fin (l n+1)) : ginibreMatrixOperatorNorm (Y n x i)≤ρ n :=
        le_of_not_gt fun h ↦ hOutside (Or.inl (Or.inl ⟨i,h⟩))
      have hE : ρ n*∑ i, ginibreMatrixOperatorNorm (Y n x i)^2≤s/3/(C+1) :=
        le_of_not_gt fun h ↦ hOutside (Or.inl (Or.inr h))
      have hQ' : ‖crossoverCenterAngularQuadraticCoefficient (Y n x)-c‖≤s/3 :=
        le_of_not_gt fun h ↦ hOutside (Or.inr h)
      obtain ⟨z,hz,hErr⟩ := H (l n) (Y n x) hnn hn hGood
      let V (i : Fin (l n+1)) := ginibreMatrixExponential ((-Complex.I) • Y n x i)
      let G := ginibreFlatAugmentedSiteEdge (l n+1) 0
      let K := G ⊗ₖ (1:Matrix (Fin k × Fin k) (Fin k × Fin k) ℂ)
      let L := (K⁻¹*crossoverCenterAngularEdgePerturbation (fun i ↦ (-Complex.I) • Y n x i)).trace
      let Q := crossoverCenterAngularQuadraticCoefficient (Y n x)
      have hErr' : ‖z-(L+Q)‖≤s/3 := by
        change ‖z-(L+Q)‖≤C*ρ n*(∑ i, ginibreMatrixOperatorNorm (Y n x i)^2) at hErr
        refine hErr.trans ?_
        have h₀ : 0≤ρ n*(∑ i, ginibreMatrixOperatorNorm (Y n x i)^2) :=
          mul_nonneg hnn (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        have h := (le_div_iff₀ hCB).mp hE
        nlinarith only [h,h₀]
      have hK : K.det≠0 := by
        have hG : IsUnit G.det := (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le
          (l n) 0 (by norm_num : (0:ℝ)<1) (by simp)).1
        exact (ginibreKronecker_one_det_inv G hG).1.ne_zero
      have hRat : crossoverCenterAngularDeterminantPhaseRemoved (Y n x)=Complex.exp (z-L) := by
        change (crossoverLocalGaugedAugmented (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) V 0).det /
          (K.det*Complex.exp L)=_
        change (crossoverLocalGaugedAugmented (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) V 0).det =
          K.det*Complex.exp z at hz
        rw [hz, Complex.exp_sub]
        field_simp [hK,Complex.exp_ne_zero]
      have hNorm : ‖(z-L)-c‖<s := by
        rw [show (z-L)-c=(z-(L+Q))+(Q-c) by abel]
        have h := (norm_add_le _ _).trans (add_le_add hErr' hQ')
        linarith
      change e<‖crossoverCenterAngularDeterminantPhaseRemoved (Y n x)-Complex.exp c‖ at hx
      rw [hRat] at hx
      have h := hExp (show dist (z-L) c<s by rwa [dist_eq_norm])
      rw [dist_eq_norm] at h
      exact hx.not_ge h.le
    _ ≤ (μ n).real (A n∪B n)+(μ n).real (D n) := measureReal_union_le _ _
    _ ≤ _ := add_le_add (measureReal_union_le _ _) le_rfl

end NHBandPoisson
