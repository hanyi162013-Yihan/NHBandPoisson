module

public import NHBandPoisson.GinibreIndependentGaussianBlockCoupling
public import NHBandPoisson.GinibreWeightedExponentialMoments
public import NHBandPoisson.DependentRowProduct

/-! Joining independent directions and gamma masses yields one
standard complex Gaussian vector in the physical site coordinates. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NHBandPoisson

private theorem map_prod_pi_zip {I E F : Type*} [Fintype I] [MeasurableSpace E] [MeasurableSpace F]
    (μ : Measure E) (ν : Measure F) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ((Measure.pi (fun _ : I ↦ μ)).prod (Measure.pi (fun _ : I ↦ ν))).map
      (fun p : (I→E)×(I→F) ↦ fun i ↦ (p.1 i,p.2 i))=Measure.pi (fun _ : I ↦ μ.prod ν) := by
  let μI := Measure.pi (fun _ : I ↦ μ)
  let νI := Measure.pi (fun _ : I ↦ ν)
  let Z (p : (I→E)×(I→F)) (i : I) := (p.1 i,p.2 i)
  have hZ : Measurable Z := measurable_pi_iff.mpr fun i ↦
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
  change (μI.prod νI).map Z=_
  symm
  apply Measure.pi_eq
  intro S hS
  rw [Measure.map_apply hZ (MeasurableSet.univ_pi hS),Measure.prod_apply (hZ (MeasurableSet.univ_pi hS))]
  let G (i : I) (u : E) := ν ((fun y : F ↦ (u,y)) ⁻¹' S i)
  have hG (i : I) : Measurable (G i) := measurable_measure_prodMk_left (hS i)
  have hSlice (u : I→E) :
      νI ((fun y ↦ (u,y)) ⁻¹' (Z ⁻¹' univ.pi S))=∏ i,G i (u i) := by
    have hEq : (fun y ↦ (u,y)) ⁻¹' (Z ⁻¹' univ.pi S)=univ.pi (fun i ↦ (fun y ↦ (u i,y)) ⁻¹' S i) := by
      ext y
      simp only [mem_preimage,mem_univ_pi,Z]
    rw [hEq,Measure.pi_pi]
  simp_rw [hSlice]
  let _ : MeasureSpace E := ⟨μ⟩
  have h : (∫⁻ u : I→E,∏ i,G i (u i) ∂μI)=∏ i,∫⁻ x,G i x ∂μ := lintegral_pi_prod G hG
  change (∫⁻ u : I→E,∏ i,G i (u i) ∂μI)=∏ i,(μ.prod ν) (S i)
  rw [h]
  apply Finset.prod_congr rfl
  intro i _
  exact (Measure.prod_apply (hS i)).symm

def ginibreCoupledGaussianRaw {W L : ℕ} (p : (Fin L→Fin W→ℂ)×(Fin L→ℝ))
    (i : Fin L×Fin W) : ℂ :=
  (Real.sqrt (p.2 i.1):ℂ)*p.1 i.1 i.2

theorem measurable_ginibreCoupledGaussianRaw {W L : ℕ} :
    Measurable (ginibreCoupledGaussianRaw (W:=W) (L:=L)) := by
  apply measurable_pi_iff.mpr
  rintro ⟨b,j⟩
  exact (Complex.continuous_ofReal.measurable.comp
    (Real.continuous_sqrt.measurable.comp ((measurable_pi_apply b).comp measurable_snd))).mul
    ((measurable_pi_apply j).comp ((measurable_pi_apply b).comp measurable_fst))

set_option maxHeartbeats 4100000 in
theorem map_ginibreCoupledGaussianRaw (L k : ℕ) :
    ((Measure.pi (fun _ : Fin L ↦ kernelSphereLaw (Fin (k+1)))).prod
      (Measure.pi (fun _ : Fin L ↦ gammaMeasure (k+1) 1))).map ginibreCoupledGaussianRaw=
      Measure.pi (fun _ : Fin L×Fin (k+1) ↦ circularGaussian (1/2)) := by
  let μ := kernelSphereLaw (Fin (k+1))
  let ν := gammaMeasure (k+1) 1
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_gammaMeasure (by positivity) zero_lt_one
  let a := MeasurableEquiv.curry (Fin L) (Fin (k+1)) ℂ
  let S (x : Fin L→((Fin (k+1)→ℂ)×ℝ)) := fun i ↦ (Real.sqrt (x i).2:ℂ) • (x i).1
  let Z (p : (Fin L→Fin (k+1)→ℂ)×(Fin L→ℝ)) := fun i ↦ (p.1 i,p.2 i)
  have hZ : Measurable Z := measurable_pi_iff.mpr fun i ↦
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
  have hS : Measurable S := by
    apply measurable_pi_iff.mpr
    intro i
    exact ((Complex.continuous_ofReal.measurable.comp
      (Real.continuous_sqrt.measurable.comp measurable_snd)).smul measurable_fst).comp (measurable_pi_apply i)
  have hA := (measurePreserving_curry_const (I:=Fin L) (J:=Fin (k+1)) (circularGaussian (1/2))).symm a
  change (((Measure.pi (fun _ : Fin L ↦ μ)).prod (Measure.pi (fun _ : Fin L ↦ ν))).map ((a.symm∘S)∘Z))=_
  rw [← Measure.map_map (a.symm.measurable.comp hS) hZ,map_prod_pi_zip,
    ← Measure.map_map a.symm.measurable hS]
  have he := map_ginibreIndependentGaussianBlockCoupling L k
  change (Measure.pi (fun _ : Fin L ↦ μ.prod ν)).map S=_ at he
  rw [he]
  exact hA.map_eq

end NHBandPoisson
