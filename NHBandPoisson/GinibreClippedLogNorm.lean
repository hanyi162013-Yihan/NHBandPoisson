module

public import NHBandPoisson.GinibreClippedUnitaryLog
public import NHBandPoisson.GinibreMatrixNormComparison
public import NHBandPoisson.GinibreHaarGaussianStep

/-! The clipped matrix logarithm is odd under inversion and bounded
by a constant times the Hilbert–Schmidt distance to the identity. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Matrix Asymptotics
open scoped Matrix.Norms.Operator Topology

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "operatorTopology" =>
  Matrix.linftyOpNormedAddCommGroup.toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

private theorem exists_ginibreMatrixLogNear_norm_le :
    ∃ r K : ℝ, 0<r ∧ 0<K ∧ ∀ X : M, ‖X-1‖<r →
      ‖ginibreMatrixLogNear X‖≤K*‖X-1‖ := by
  let : TopologicalSpace M := operatorTopology
  have h := (ginibreMatrixLogNear_hasStrictFDerivAt (k:=k)).hasFDerivAt.isBigO_sub
  rw [ginibreMatrixLogNear_one] at h
  obtain ⟨K,hK,hL⟩ := h.exists_pos
  have he : ∀ᶠ X : M in 𝓝 (1:M), ‖ginibreMatrixLogNear X‖≤K*‖X-1‖ := by
    simpa only [sub_zero] using hL.bound
  obtain ⟨r,hr,hBall⟩ := Metric.eventually_nhds_iff_ball.mp he
  exact ⟨r,K,hr,hK,fun X hx ↦ hBall X (by rw [Metric.mem_ball,dist_eq_norm]; exact hx)⟩

set_option maxHeartbeats 1000000 in
theorem exists_ginibreClippedUnitaryLog_energy {εmax s : ℝ} (hmax : 0<εmax) (hs : 0<s) :
    ∃ (ε C : ℝ) (ζ : U → M), 0<ε ∧ ε≤εmax ∧ 0<C ∧
      Measurable ζ ∧ (∀ u : U, ζ u⁻¹=-ζ u) ∧ (∀ u : U, (ζ u).IsHermitian) ∧
      (∀ u : U, ginibreAngularStepEnergy u<ε →
        ζ u=ginibreHermitianLogNear u.val ∧ ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ u : U, ε≤ginibreAngularStepEnergy u → ζ u=0) ∧
      (∀ u : U, ‖ζ u‖≤C*Real.sqrt (ginibreAngularStepEnergy u)) ∧
      (∀ u : U, ‖ζ u‖≤s) := by
  obtain ⟨rA,hrA,hChart⟩ := ginibreHermitianLog_on_ball (k:=k)
  obtain ⟨rB,K,hrB,hK,hLip⟩ := exists_ginibreMatrixLogNear_norm_le (k:=k)
  let r := min rA rB
  have hr : 0<r := lt_min hrA hrB
  let q := r/((k:ℝ)+1)
  let C := K*((k:ℝ)+1)
  let ε := min εmax (min (q^2) ((s/C)^2))
  have hC₀ : 0<C := by unfold C; positivity
  have hq : 0<q := by unfold q; positivity
  have hε : 0<ε := lt_min hmax (lt_min (sq_pos_of_pos hq) (sq_pos_of_pos (div_pos hs hC₀)))
  let S : Set U := {u | ginibreAngularStepEnergy u<ε}
  have hS : MeasurableSet S := measurableSet_lt measurable_ginibreAngularStepEnergy measurable_const
  have hNear (u : U) (hu : u∈S) : ‖u.val-1‖<r := by
    have hSq : ginibreAngularStepEnergy u<q^2 :=
      (show ginibreAngularStepEnergy u<ε from hu).trans_le
        ((min_le_right _ _).trans (min_le_left _ _))
    have h := (Real.sqrt_lt (ginibreAngularStepEnergy_nonneg u) hq.le).mpr hSq
    calc
      _ ≤ (k:ℝ)*Real.sqrt (ginibreAngularStepEnergy u) :=
        ginibreMatrixOperatorNorm_le_hilbertSchmidt (u.val-1)
      _ ≤ ((k:ℝ)+1)*Real.sqrt (ginibreAngularStepEnergy u) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.sqrt_nonneg _)
      _ < ((k:ℝ)+1)*q := mul_lt_mul_of_pos_left h (by positivity)
      _ = _ := by unfold q; field_simp
  have hA (u : U) (hu : u∈S) : u.val∈Metric.ball (1:M) rA := by
    rw [Metric.mem_ball,dist_eq_norm]
    exact (hNear u hu).trans_le (min_le_left _ _)
  classical
  let z (u : U) := ginibreHermitianLogNear u.val
  let ζ := S.indicator z
  have hζ : Measurable ζ := by
    refine Measurable.of_eval_matrix ζ fun i j ↦ ?_
    have hC : ContinuousOn (fun u : U ↦ z u i j) S := by
      intro u hu
      have hLog := (hChart u.val (hA u hu)).1
      have hScl : Continuous (fun X : M ↦ (-Complex.I) • X) :=
        ((-Complex.I) • (1 : M →L[ℂ] M)).continuous
      have hZ : ContinuousAt (fun X : M ↦ ginibreHermitianLogNear X) u.val :=
        hScl.continuousAt.comp hLog
      have hV : Continuous (Subtype.val : U → M) := continuous_subtype_val
      have hE : Continuous (fun X : M ↦ X i j) := (continuous_apply j).comp (continuous_apply i)
      exact (hE.continuousAt.comp (hZ.comp hV.continuousAt)).continuousWithinAt
    have hZ : ContinuousOn (fun _ : U ↦ (0:ℂ)) Sᶜ := continuous_const.continuousOn
    have he : (fun u ↦ ζ u i j) = S.piecewise (fun u ↦ z u i j) (fun _ ↦ 0) := by
      funext u
      by_cases hu : u∈S <;> simp [ζ,Set.piecewise,hu]
    rw [he]
    exact hC.measurable_piecewise hZ hS
  have hNorm (u : U) : ‖ζ u‖≤C*Real.sqrt (ginibreAngularStepEnergy u) := by
    by_cases hu : u∈S
    · have hU := (hNear u hu).trans_le (min_le_right rA rB)
      have h := hLip u.val hU
      rw [show ζ u=z u from indicator_of_mem hu _]
      change ‖ginibreHermitianLogNear u.val‖≤_
      rw [ginibreHermitianLogNear,norm_smul,
        norm_neg,Complex.norm_I,one_mul]
      refine h.trans ((mul_le_mul_of_nonneg_left
        (ginibreMatrixOperatorNorm_le_hilbertSchmidt (u.val-1)) hK.le).trans ?_)
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      unfold C
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hK.le
    · rw [show ζ u=0 from indicator_of_notMem hu _,norm_zero]
      unfold C
      positivity

  refine ⟨ε,C,ζ,hε,min_le_left _ _,hC₀,hζ,?_,?_,?_,?_,hNorm,?_⟩
  · intro u
    by_cases hu : u∈S
    · have hu' : u⁻¹∈S := by
        change ginibreAngularStepEnergy u⁻¹<ε
        rwa [ginibreAngularStepEnergy_inv]
      rw [show ζ u=z u from indicator_of_mem hu _,show ζ u⁻¹=z u⁻¹ from indicator_of_mem hu' _]
      have he : (u⁻¹).val = u.val⁻¹ :=
        (Matrix.inv_eq_right_inv (Unitary.mul_star_self_of_mem u.property)).symm
      unfold z
      rw [he]
      exact (hChart u.val (hA u hu)).2.1
    · have hu' : u⁻¹∉S := by
        change ¬ginibreAngularStepEnergy u⁻¹<ε
        rwa [ginibreAngularStepEnergy_inv]
      rw [show ζ u=0 from indicator_of_notMem hu _,show ζ u⁻¹=0 from indicator_of_notMem hu' _,neg_zero]
  · intro u
    by_cases hu : u∈S
    · rw [show ζ u=z u from indicator_of_mem hu _]
      exact (hChart u.val (hA u hu)).2.2.1 u.property
    · rw [show ζ u=0 from indicator_of_notMem hu _]
      exact Matrix.isHermitian_zero
  · intro u hu
    have hMem : u∈S := hu
    rw [show ζ u=z u from indicator_of_mem hMem _]
    exact ⟨rfl,by
      rw [show Complex.I • z u=ginibreMatrixLogNear u.val from ginibre_I_smul_hermitianLogNear _]
      exact (hChart u.val (hA u hMem)).2.2.2⟩
  · intro u hu
    exact indicator_of_notMem (show u∉S from not_lt.mpr hu) _
  · intro u
    by_cases hu : u∈S
    · have hSq : ginibreAngularStepEnergy u<(s/C)^2 :=
        (show ginibreAngularStepEnergy u<ε from hu).trans_le
          ((min_le_right _ _).trans (min_le_right _ _))
      have h := (Real.sqrt_lt (ginibreAngularStepEnergy_nonneg u) (div_nonneg hs.le hC₀.le)).mpr hSq
      calc
        ‖ζ u‖ ≤ C*Real.sqrt (ginibreAngularStepEnergy u) := hNorm u
        _ ≤ C*(s/C) := mul_le_mul_of_nonneg_left h.le hC₀.le
        _ = s := by field_simp
    · rw [show ζ u=0 from indicator_of_notMem hu _,norm_zero]
      exact hs.le

end NHBandPoisson
