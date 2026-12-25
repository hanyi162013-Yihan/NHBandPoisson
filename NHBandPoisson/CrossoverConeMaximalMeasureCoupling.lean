module

public import NHBandPoisson.MeasureTotalVariationMapProduct
public import Mathlib.MeasureTheory.Measure.Sub
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Probability measures admit a coupling whose off-diagonal mass is
at most half their total variation distance. -/

public noncomputable section

open Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace NHBandPoisson

set_option maxHeartbeats 2300000 in
theorem exists_probabilityMeasure_coupling_offDiagonal_le_tvDist {X : Type*}
    [MeasurableSpace X] [MeasurableEq X]
    (μ ν : ProbabilityMeasure X) :
    ∃ π : ProbabilityMeasure (X × X), π.map Prod.fst = μ ∧ π.map Prod.snd = ν ∧
      (π : Measure (X × X)).real {p | p.1 ≠ p.2} ≤ tvDist (μ : Measure X) ν / 2 := by
  let M := (μ : Measure X)
  let N := (ν : Measure X)
  obtain ⟨S,hS⟩ := exists_isHahnDecomposition M N
  let A := M.restrict S + N.restrict Sᶜ
  have hAM : A ≤ M := (add_le_add le_rfl hS.ge_on_compl).trans_eq
    (Measure.restrict_add_restrict_compl hS.measurableSet)
  have hAN : A ≤ N := (add_le_add hS.le_on le_rfl).trans_eq
    (Measure.restrict_add_restrict_compl hS.measurableSet)
  have : IsFiniteMeasure A := isFiniteMeasure_of_le M hAM
  let U := M-A
  let V := N-A
  have : IsFiniteMeasure U := isFiniteMeasure_of_le M Measure.sub_le
  have : IsFiniteMeasure V := isFiniteMeasure_of_le N Measure.sub_le
  let d := U univ
  have hUV : V univ = d := by
    dsimp [d,U,V]
    rw [Measure.sub_apply MeasurableSet.univ hAM,Measure.sub_apply MeasurableSet.univ hAN,
      show M univ = 1 from measure_univ,show N univ = 1 from measure_univ]
  have hU : U+A = M := Measure.sub_add_cancel_of_le hAM
  have hV : V+A = N := Measure.sub_add_cancel_of_le hAN
  have hAMass : d + A univ = 1 := by
    change U univ + A univ = 1
    rw [← Measure.add_apply,hU,show M univ = 1 from measure_univ]
  have hd : d ≠ ∞ := measure_ne_top _ _
  have hRealA : A.real univ = M.real S+N.real Sᶜ := by
    unfold A
    rw [measureReal_def,Measure.add_apply,Measure.restrict_apply_univ,Measure.restrict_apply_univ,ENNReal.toReal_add
      (measure_ne_top _ _) (measure_ne_top _ _)]
    rfl
  have hMassM : M.real S + M.real Sᶜ = 1 := by
    have h := congrArg (fun x : Measure X ↦ x.real univ) (Measure.restrict_add_restrict_compl (μ := M) hS.measurableSet)
    simpa only [measureReal_def,Measure.add_apply,Measure.restrict_apply_univ,ENNReal.toReal_add
      (measure_ne_top _ _) (measure_ne_top _ _),show M univ = 1 from measure_univ,
      ENNReal.toReal_one] using h
  have hMassN : N.real S + N.real Sᶜ = 1 := by
    have h := congrArg (fun x : Measure X ↦ x.real univ) (Measure.restrict_add_restrict_compl (μ := N) hS.measurableSet)
    simpa only [measureReal_def,Measure.add_apply,Measure.restrict_apply_univ,ENNReal.toReal_add
      (measure_ne_top _ _) (measure_ne_top _ _),show N univ = 1 from measure_univ,
      ENNReal.toReal_one] using h
  have hDR : d.toReal = tvDist M N / 2 := by
    have h := congrArg ENNReal.toReal hAMass
    rw [ENNReal.toReal_add hd (measure_ne_top A _),ENNReal.toReal_one] at h
    change d.toReal + A.real univ = 1 at h
    rw [hRealA] at h
    rw [hS.tvDist_eq]
    linarith only [h,hMassM,hMassN]
  let B := d⁻¹ • U.prod V
  have hOne : d⁻¹ * d = if d = 0 then 0 else 1 := by
    split
    · simp_all
    · exact ENNReal.inv_mul_cancel ‹_› hd
  have hBU : B.map Prod.fst = U := by
    unfold B
    rw [Measure.map_smul _ measurable_fst.aemeasurable,Measure.map_fst_prod,hUV,smul_smul,hOne]
    split
    · have hzero : U = 0 := Measure.measure_univ_eq_zero.mp ‹d = 0›
      simp [hzero]
    · exact one_smul _ _
  have hBV : B.map Prod.snd = V := by
    unfold B
    rw [Measure.map_smul _ measurable_snd.aemeasurable,Measure.map_snd_prod,show U univ = d from rfl,smul_smul,hOne]
    split
    · have hzero : V = 0 := Measure.measure_univ_eq_zero.mp (hUV.trans ‹d = 0›)
      simp [hzero]
    · exact one_smul _ _
  have hBMass : B univ = d := by
    have h := congrArg (fun W : Measure X ↦ W univ) hBU
    simpa only [Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ] using h
  let D : X → X × X := fun x ↦ (x,x)
  have hD : Measurable D := measurable_id.prodMk measurable_id
  let Q := A.map D + B
  have hQM : Q.map Prod.fst = M := by
    unfold Q
    rw [Measure.map_add _ _ measurable_fst,Measure.map_map measurable_fst hD,hBU]
    change A.map id + U = M
    rw [Measure.map_id,add_comm,hU]
  have hQN : Q.map Prod.snd = N := by
    unfold Q
    rw [Measure.map_add _ _ measurable_snd,Measure.map_map measurable_snd hD,hBV]
    change A.map id + V = N
    rw [Measure.map_id,add_comm,hV]
  have hQP : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp (hQM ▸ inferInstance)
  let π : ProbabilityMeasure (X × X) := ⟨Q,hQP⟩
  refine ⟨π,?_,?_,?_⟩
  · exact ProbabilityMeasure.toMeasure_injective hQM
  · exact ProbabilityMeasure.toMeasure_injective hQN
  change Q.real {p : X × X | p.1 ≠ p.2} ≤ _
  rw [← hDR]
  apply ENNReal.toReal_mono hd
  have hΔ : MeasurableSet {p : X × X | p.1 ≠ p.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  have hNot : (A.map D) {p : X × X | p.1 ≠ p.2} = 0 := by
    rw [Measure.map_apply hD hΔ]
    change A {x : X | x ≠ x} = 0
    simp
  unfold Q
  rw [Measure.add_apply,hNot,zero_add,← hBMass]
  exact measure_mono (subset_univ _)

end NHBandPoisson
