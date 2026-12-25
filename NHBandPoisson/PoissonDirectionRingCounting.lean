module

public import NHBandPoisson.PoissonDirectionRingProfile
public import NHBandPoisson.RingProfileMomentIntensity
public import NHBandPoisson.SphericalCoordinateShareMoments
public import NHBandPoisson.KernelThetaDensity

/-! Disintegrate the counting measure at any row into the logarithmic
mass profile and an independent Beta coordinate. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson.DirectionRing

open MeasureTheory.Measure

variable {ℓ : ℕ}


variable {m k : ℕ}

private theorem coord_cdf (j : Fin (m+1)) (t : ℝ) :
    (sphericalCoordinateShareLaw (m+1)).map (fun x ↦ x j) (Iic t) =
      if t < 0 then 0 else if t < 1 then 1-ENNReal.ofReal ((1-t)^m) else 1 := by
  let μ := sphericalCoordinateShareLaw (m+1)
  let F (x : Fin (m+1) → ℝ) := x j
  have hF : Measurable F := measurable_pi_apply j
  have hC : F ⁻¹' Iic t = {x | t<x j}ᶜ := by ext x; simp [F,not_lt]
  rw [Measure.map_apply hF measurableSet_Iic,hC,
    measure_compl (measurableSet_lt measurable_const hF) (measure_ne_top _ _),measure_univ]
  split
  next ht =>
    have hAE : {x : Fin (m+1) → ℝ | t<x j} =ᵐ[μ] univ := by
      filter_upwards [ae_sphericalCoordinateShareLaw_mem_unitInterval j] with v hv
      simp only [mem_univ]
      exact eq_true (ht.trans_le hv.1)
    change 1-μ {x | t<x j} = 0
    rw [measure_congr hAE,measure_univ,tsub_self]
  next ht =>
    split
    next h => rw [sphericalCoordinateShareLaw_tail j (le_of_not_gt ht) h]
    next h => rw [sphericalCoordinateShareLaw_tail_zero_of_one_le j (le_of_not_gt h),tsub_zero]

theorem share_map (i : Site (m+1) ℓ) :
    (blockCoordinateShareLaw (m+1) ℓ).map (fun s ↦ s i.1 i.2) = kernelThetaLaw m := by
  let μ := sphericalCoordinateShareLaw (m+1)
  let v (j : Fin (m+1)) (x : Fin (m+1) → ℝ) := x j
  have hv (j) : Measurable (v j) := measurable_pi_apply j
  have h (j) : IsProbabilityMeasure (μ.map (v j)) :=
    (Measure.isProbabilityMeasure_map_iff (hv j).aemeasurable).mpr inferInstance
  have he : μ.map (v i.2) = μ.map (v 0) :=
    Measure.ext_of_Iic _ _ fun t ↦ (coord_cdf i.2 t).trans (coord_cdf 0 t).symm
  change (Measure.pi fun _ : Fin ℓ ↦ μ).map (v i.2 ∘ Function.eval i.1) = _
  rw [← Measure.map_map (hv _) (measurable_pi_apply i.1),
    (measurePreserving_eval (fun _ : Fin ℓ ↦ μ) i.1).map_eq,he]
  unfold μ sphericalCoordinateShareLaw
  rw [Measure.map_map (hv _) measurable_squaredDirectionShares]
  rfl

def steps (a : Fin (k+1) → ℝ) : RingIncrements (k+1) :=
  pinnedIncrementEquiv k (fun j ↦ Real.log (a j.succ) - Real.log (a 0))

theorem measurable_steps : Measurable (steps (k:=k)) :=
  (pinnedIncrementEquiv k).continuous.measurable.comp (Measurable.of_eval fun j ↦
    (measurable_pi_apply j.succ).log.sub (measurable_pi_apply 0).log)

theorem counting_share (hk : 4≤k+1) (i : Site (m+2) (k+1))
    {F : ℝ × ℂ × RingIncrements (k+1) → ℝ≥0∞} (hF : Measurable F) :
    let μ := rightEigenpairCountingMeasure (m+2) (k+1)
    (∫⁻ p, F (eigenlineCoordinateShares p.2 i.1 i.2,p.1,
      pinnedIncrementEquiv k (markedLogMassProfile p.2)) ∂μ) =
      ∫⁻ u, ∫⁻ p, F (u,p.1,pinnedIncrementEquiv k (markedLogMassProfile p.2))
        ∂μ ∂kernelThetaLaw (m+1) := by
  intro μ
  let : IsFiniteMeasure μ := ⟨by
    unfold μ
    rw [rightEigenpairCountingMeasure_univ]
    exact ENNReal.natCast_lt_top _⟩
  let M := ℂ × (Fin (k+1) → ℝ)
  let S := Fin (k+1) → Fin (m+2) → ℝ
  let B := blockCoordinateShareLaw (m+2) (k+1)
  let D := μ.map spectralAndBlockMasses
  let G (p : M × S) := F (p.2 i.1 i.2,p.1.1,steps p.1.2)
  let T (p : EigenpairMark (m+2) (k+1)) := (spectralAndBlockMasses p,eigenlineCoordinateShares p.2)
  have hT : Measurable T := measurable_spectralAndBlockMasses.prodMk
    (measurable_eigenlineCoordinateShares.comp measurable_snd)
  have hG : Measurable G := hF.comp (((measurable_pi_apply i.2).comp
    ((measurable_pi_apply i.1).comp measurable_snd)).prodMk ((measurable_fst.comp measurable_fst).prodMk
      (measurable_steps.comp (measurable_snd.comp measurable_fst))))
  have hTD : μ.map T = D.prod B :=
    map_rightEigenpairCountingMeasure_blockCoordinateShares (by omega) hk
  let v (s : S) := s i.1 i.2
  have hv : Measurable v := (measurable_pi_apply _).comp (measurable_pi_apply _)
  let J (p : ℝ × EigenpairMark (m+2) (k+1)) :=
    F (p.1,p.2.1,pinnedIncrementEquiv k (markedLogMassProfile p.2.2))
  have hJ : Measurable J := hF.comp (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    ((pinnedIncrementEquiv k).continuous.measurable.comp
      (measurable_markedLogMassProfile.comp (measurable_snd.comp measurable_snd)))))
  change (∫⁻ p, G (T p) ∂μ) = ∫⁻ u, ∫⁻ p, J (u,p) ∂μ ∂kernelThetaLaw (m+1)
  rw [← lintegral_map hG hT,hTD,lintegral_prod_symm _ hG.aemeasurable,← share_map i,
    lintegral_map hJ.lintegral_prod_right' hv]
  refine lintegral_congr fun s ↦ ?_
  exact lintegral_map (hG.comp (measurable_id.prodMk measurable_const)) measurable_spectralAndBlockMasses

end NHBandPoisson.DirectionRing

