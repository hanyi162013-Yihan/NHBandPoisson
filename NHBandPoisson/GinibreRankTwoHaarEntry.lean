module

public import NHBandPoisson.SphericalCoordinateShareMoments
public import NHBandPoisson.ComplexUnitaryHaar
public import NHBandPoisson.RealProbabilityQuantile

/-! A squared entry of a Haar unitary of size two is uniform on the unit interval. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem map_sphericalCoordinateShareLaw_two_uniform (j : Fin 2) :
    (sphericalCoordinateShareLaw 2).map (fun u ↦ u j)=uniformUnitLevelMeasure := by
  let μ := sphericalCoordinateShareLaw 2
  let F (u : Fin 2 → ℝ) := u j
  have hF : Measurable F := measurable_pi_apply j
  apply Measure.ext_of_Iic
  intro t
  rw [Measure.map_apply hF measurableSet_Iic]
  have hC : F ⁻¹' Iic t = {u : Fin 2 → ℝ | t<u j}ᶜ := by
    ext u
    simp [F,not_lt]
  rw [hC,measure_compl (measurableSet_lt measurable_const hF) (measure_ne_top _ _),measure_univ]
  by_cases ht : 0≤t
  · by_cases ht' : t<1
    · rw [sphericalCoordinateShareLaw_tail (n:=1) j ht ht',pow_one,uniformUnitLevelMeasure_Iic ht'.le,
        ← ENNReal.ofReal_one,← ENNReal.ofReal_sub 1 (sub_nonneg.mpr ht'.le),sub_sub_cancel]
    · have hT : 1≤t := le_of_not_gt ht'
      rw [sphericalCoordinateShareLaw_tail_zero_of_one_le j hT,tsub_zero]
      rw [uniformUnitLevelMeasure,Measure.restrict_apply measurableSet_Iic,
        Set.inter_eq_right.mpr (fun x hx ↦ hx.2.le.trans hT)]
      simp
  · have hT : t<0 := lt_of_not_ge ht
    have hAE : {u : Fin 2 → ℝ | t<u j} =ᵐ[μ] univ := by
      filter_upwards [ae_sphericalCoordinateShareLaw_mem_unitInterval j] with v hv
      simp only [mem_univ]
      exact eq_true (hT.trans_le hv.1)
    have hEq : μ {u : Fin 2 → ℝ | t<u j}=1 := (measure_congr hAE).trans measure_univ
    change 1-μ {u : Fin 2 → ℝ | t<u j}=_
    rw [hEq,tsub_self,uniformUnitLevelMeasure_Iic (by linarith),ENNReal.ofReal_eq_zero.mpr hT.le]

theorem map_ginibreHaarTwo_entrySq_uniform :
    (complexUnitaryHaar (Fin 2)).map
      (fun u : ComplexUnitary (Fin 2) ↦ ‖u.val 0 0‖^2) = uniformUnitLevelMeasure := by
  let e : Fin 2 → ℂ := Pi.single 0 1
  have he : directionLengthSq e=1 := by
    simp only [directionLengthSq,e,Pi.single_apply]
    simp_rw [apply_ite (fun z : ℂ ↦ ‖z‖^2)]
    simp
  let T (u : ComplexUnitary (Fin 2)) := u.val *ᵥ e
  let C (v : Fin 2 → ℂ) := ‖v 0‖^2
  have hT : Measurable T := (continuous_subtype_val.matrix_mulVec continuous_const).measurable
  have hC : Measurable C := ((continuous_apply 0).norm.pow 2).measurable
  have hEq (u : ComplexUnitary (Fin 2)) : C (T u)=‖u.val 0 0‖^2 := by
    simp [C,T,e]
  have hm := map_complexUnitaryHaar_mulVec_eq_kernelSphereLaw he
  change (complexUnitaryHaar (Fin 2)).map T=kernelSphereLaw (Fin 2) at hm
  simp_rw [← hEq]
  rw [← show C ∘ T=(fun u ↦ C (T u)) from rfl,← Measure.map_map hC hT,hm]
  have hh := map_sphericalCoordinateShareLaw_two_uniform (0:Fin 2)
  rw [sphericalCoordinateShareLaw,Measure.map_map (measurable_pi_apply _) measurable_squaredDirectionShares] at hh
  exact hh

end NHBandPoisson
