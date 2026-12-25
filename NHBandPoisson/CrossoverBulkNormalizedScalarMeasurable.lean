module

public import NHBandPoisson.CrossoverBulkNormalizedScalarFactor
public import NHBandPoisson.CrossoverBulkPhysicalRadialIntegrability
public import NHBandPoisson.CrossoverCenterPhysicalDeterminantMeasurable
public import NHBandPoisson.GinibreGramRadialIntegrability

/-! The bulk determinant ratio and the two linear normalizations are
jointly measurable, including when the determinant vanishes. -/

@[expose] public noncomputable section

open Matrix MeasureTheory

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "G" => ComplexUnitary F
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "V" => (J×(F×F)→ℝ)

set_option maxHeartbeats 3800000 in
private theorem measurable_ringGaugedAugmented {Ω : Type*} [MeasurableSpace Ω]
    (a : ℂ) {g h R : Ω→J→M} {u : Ω→J→G}
    (hg : Measurable g) (hh : Measurable h) (hR : Measurable R) (hu : Measurable u) :
    Measurable (fun z ↦ ginibreRingGaugedAugmented (g z) (h z) (R z) (u z) a) := by
  have hg₁ (i : J) : Measurable (fun z ↦ g z i) := (measurable_pi_apply i).comp hg
  have hh₁ (i : J) : Measurable (fun z ↦ h z i) := (measurable_pi_apply i).comp hh
  have hR₁ (i : J) : Measurable (fun z ↦ R z i) := (measurable_pi_apply i).comp hR
  have hU (i : J) : Measurable (fun z ↦ (u z i).val) :=
    measurable_subtype_coe.comp ((measurable_pi_apply i).comp hu)
  have hRel (i j : J) : Measurable (fun z ↦ ginibreRingRelativeUnitary (u z) i j) :=
    ginibreMeasurable_matrix_mul (hU i) (continuous_id.matrix_conjTranspose.measurable.comp (hU j))
  have hCov (i : J) : Measurable (fun z ↦ ginibreLocalSpecialEdgeCovariance (g z i) (h z i)) :=
    measurable_crossoverPhysicalLocalCovariance (hg₁ i) (hh₁ i)
  have hTheta (i j : J) : Measurable (fun z ↦ ginibreRingLocalTheta (g z) (h z) i j) := by
    have hG : Measurable (fun z ↦ g z i*(g z i)ᴴ) :=
      ginibreMeasurable_matrix_mul (hg₁ i) (continuous_id.matrix_conjTranspose.measurable.comp (hg₁ i))
    have hH : Measurable (fun z ↦ h z i*(h z i)ᴴ) :=
      ginibreMeasurable_matrix_mul (hh₁ i) (continuous_id.matrix_conjTranspose.measurable.comp (hh₁ i))
    have hW : Measurable (fun z ↦ ginibreLocalSpecialWeight (g z i) (h z i)) := by
      apply Measurable.of_eval_matrix
      intro p q
      change Measurable (fun z ↦ (1/3:ℂ)*((g z i*(g z i)ᴴ) p q+(1:M) p q+(h z i*(h z i)ᴴ) p q))
      exact (((hG.eval_matrix (i:=p) (j:=q)).add_const _).add (hH.eval_matrix (i:=p) (j:=q))).const_mul _
    have hI := measurable_crossoverPhysicalMatrixInv hW
    have hL : Measurable (fun z ↦ ginibreLocalSpecialThetaLeft (g z i) (h z i)) := by
      have hM := ginibreMeasurable_matrix_mul hI (hg₁ i)
      apply Measurable.of_eval_matrix
      intro p q
      exact (hM.eval_matrix (i:=p) (j:=q)).const_mul (1/3:ℂ)
    have hR : Measurable (fun z ↦ ginibreLocalSpecialThetaRight (g z i) (h z i)) := by
      have hM := ginibreMeasurable_matrix_mul hI hH
      apply Measurable.of_eval_matrix
      intro p q
      exact (hM.eval_matrix (i:=p) (j:=q)).const_mul (-1/3:ℂ)
    apply Measurable.of_eval_matrix
    intro p q
    by_cases h₁ : j=(finRotate (l+1)).symm i <;> by_cases h₂ : j=i
    · simp only [ginibreRingLocalTheta,ite_eq_left h₁,ite_eq_left h₂,Matrix.add_apply]
      exact (hL.eval_matrix (i:=p) (j:=q)).add (hR.eval_matrix (i:=p) (j:=q))
    · simpa only [ginibreRingLocalTheta,ite_eq_left h₁,ite_eq_right h₂,add_zero] using
        hL.eval_matrix (i:=p) (j:=q)
    · simpa only [ginibreRingLocalTheta,ite_eq_right h₁,ite_eq_left h₂,zero_add] using
        hR.eval_matrix (i:=p) (j:=q)
    · simp only [ginibreRingLocalTheta,ite_eq_right h₁,ite_eq_right h₂,add_zero]
      exact measurable_const
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  rcases i with i|i <;> rcases j with j|j
  · simp only [ginibreRingGaugedAugmented]
    split_ifs
    · exact (hR₁ i.1).eval_matrix
    · exact measurable_const
  · simp only [ginibreRingGaugedAugmented]
    exact (((hTheta i.1 j.1).eval_matrix (i:=i.2.1) (j:=j.2.1)).const_mul a).mul_const _
  · simp only [ginibreRingGaugedAugmented]
    exact (((continuous_star.measurable.comp
      ((hTheta j.1 i.1).eval_matrix (i:=j.2.1) (j:=i.2.1))).const_mul (-star a)).mul
        ((hRel i.1 j.1).eval_matrix (i:=i.2.2) (j:=j.2.2)))
  · let s := finRotate (l+1)
    have hA := ((hCov (s i.1)).eval_matrix (i:=Sum.inl i.2.1) (j:=Sum.inl j.2.1)).mul
      ((hRel i.1 (s i.1)).eval_matrix (i:=i.2.2) (j:=j.2.2))
    have hB := ((hCov i.1).eval_matrix (i:=Sum.inr i.2.1) (j:=Sum.inr j.2.1)).mul_const ((1:M) i.2.2 j.2.2)
    have hC := ((hCov j.1).eval_matrix (i:=Sum.inl i.2.1) (j:=Sum.inr j.2.1)).mul
      ((hRel i.1 j.1).eval_matrix (i:=i.2.2) (j:=j.2.2))
    have hD := ((hCov i.1).eval_matrix (i:=Sum.inr i.2.1) (j:=Sum.inl j.2.1)).mul_const ((1:M) i.2.2 j.2.2)
    simp only [ginibreRingGaugedAugmented,ginibreRingGaugedEdgeMatrix]
    change Measurable (fun z ↦
      (if i.1=j.1 then _ else 0)+(if j.1=s i.1 then _ else 0)+(if j.1=s.symm i.1 then _ else 0))
    split_ifs <;> fun_prop (disch := assumption)

theorem measurable_crossoverBulkScalarAngularPhase_comp
    {Ω : Type*} [MeasurableSpace Ω] {anchor : Ω→G} {Z : Ω→V}
    (ha : Measurable anchor) (hZ : Measurable Z) :
    Measurable (fun z ↦ crossoverBulkScalarAngularPhase (anchor z) (Z z)) := by
  let Y (z : Ω) := crossoverCenterPhysicalAngularLog (anchor z) (Z z)
  have hY : Measurable Y := by
    let f (z : G×V) := crossoverCenterPhysicalAngularLog z.1 z.2
    have hf : Measurable f := measurable_crossoverCenterPhysicalAngularLog (k:=k) (l:=l)
    let m (z : Ω) : G×V := (anchor z,Z z)
    change Measurable (f ∘ m)
    exact hf.comp (ha.prodMk hZ)
  exact
    (Finset.measurable_sum _ fun i _ ↦ continuous_id.matrix_trace.measurable.comp
      ((measurable_pi_apply i).comp hY)).const_mul (((k+1:ℂ)/2)*(-Complex.I))

set_option maxHeartbeats 3800000 in
theorem measurable_crossoverBulkNormalizedScalarFactor_comp
    {Ω : Type*} [MeasurableSpace Ω] (a : ℂ)
    {x : Ω→J→X} {anchor : Ω→G} {Z : Ω→V} {S : Ω→J→M}
    (hx : Measurable x) (ha : Measurable anchor) (hZ : Measurable Z) (hS : Measurable S) :
    Measurable (fun z ↦ crossoverBulkNormalizedScalarFactor a (x z) (anchor z) (Z z) (S z)) := by
  let γ (z : Ω) := crossoverCompactDecodedChartIncrements (Z z)
  let u (z : Ω) := ginibreClosedHeightReadout (anchor z) (γ z)
  let R (z : Ω) (i : J) := S z i-ginibreRingRadialShift (fun _ ↦ a) (u z) i
  have hγ : Measurable γ := measurable_crossoverCompactDecodedChartIncrements.comp hZ
  have hu : Measurable u := (measurable_ginibreClosedHeightReadout l).comp (ha.prodMk hγ)
  have hR : Measurable R := by
    apply measurable_pi_iff.mpr
    intro i
    apply Measurable.of_eval_matrix
    intro p q
    have hS' : Measurable (fun z : Ω ↦ S z i) := (measurable_pi_apply i).comp hS
    have hD : Measurable (fun z : Ω ↦ ginibreRingRadialShift (fun _ ↦ a) (u z) i) :=
      (measurable_ginibreRingRadialShift (fun _ ↦ a) i).comp hu
    exact (hS'.eval_matrix (i:=p) (j:=q)).sub (hD.eval_matrix (i:=p) (j:=q))
  have hT (i : J) : Measurable (fun z ↦ ginibreFrameTriangular (x z i)) :=
    continuous_ginibreFrameTriangular_allRanks.measurable.comp ((measurable_pi_apply i).comp hx)
  have hg : Measurable (fun z ↦ crossoverCenterPhysicalBackward (x z)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_crossoverPhysicalMatrixInv (hT ((finRotate (l+1)).symm i))
  have hh : Measurable (fun z ↦ crossoverCenterPhysicalForward (x z)) :=
    measurable_pi_iff.mpr hT
  have hD := measurable_ringGaugedAugmented a hg hh hR hu
  have hP : Measurable (fun z ↦ crossoverBulkScalarAngularPhase (anchor z) (Z z)) :=
    measurable_crossoverBulkScalarAngularPhase_comp (k:=k) (l:=l) ha hZ
  exact ((continuous_id.matrix_det.measurable.comp hD).div_const _).div
    (Complex.continuous_exp.measurable.comp
      (((measurable_crossoverBulkShiftedScalarFirstTrace (k:=k) (l:=l) a).comp hS).add hP))

end NHBandPoisson
