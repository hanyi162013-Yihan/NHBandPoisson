module

public import NHBandPoisson.PoissonNearestAtomIsometry
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Translating and rotating the observation axis preserves the law
of the Poisson points ordered by distance from the new origin. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

def unitComplexMulLinearIsometryEquiv (u : ℂ) (hu : ‖u‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toLinearEquiv := Units.mulLeftLinearEquiv ℝ ℂ (Units.mk0 u (fun h ↦ by simp [h] at hu))
  norm_map' w := by
    change ‖u*w‖ = ‖w‖
    rw [norm_mul,hu,one_mul]

@[simp] theorem unitComplexMulLinearIsometryEquiv_apply (u : ℂ) (hu : ‖u‖ = 1) (w : ℂ) :
    unitComplexMulLinearIsometryEquiv u hu w = u*w := rfl

namespace PlanarPoissonSample

set_option maxHeartbeats 14000000 in
theorem map_law_translatedRadialSpectralPoint_isometry {T : ℂ → ℂ}
    (hT : IsProperMap T) (hIso : Isometry T) (hMP : MeasurePreserving T volume volume) (a : ℂ) :
    law.map (fun p j ↦ T (translatedRadialSpectralPoint a p j+a)-T a) =
      law.map radialSpectralPoint := by
  let U := PlanarVagueMeasure.mapProper hT
  let F := U ∘ configuration
  have hU := (PlanarVagueMeasure.continuous_mapProper hT).measurable
  have hG : Measurable configuration := continuous_configuration.measurable
  have hF : Measurable F := hU.comp hG
  have hMap : law.map F = law.map configuration := by
    rw [← Measure.map_map hU hG]
    exact congrArg (fun p : ProbabilityMeasure PlanarVagueMeasure ↦ (p : Measure PlanarVagueMeasure))
      (unitPlanarPoissonLaw_mapProper_of_measurePreserving hT hMP)
  obtain ⟨P,hSource,hTarget,hGraphs⟩ := exists_exactObservationCoupling law law hF hG hMap
  let π : MeasurePreserving Prod.fst P law := ⟨measurable_fst,hSource⟩
  let τ : MeasurePreserving Prod.snd P law := ⟨measurable_snd,hTarget⟩
  let A (p : State) (j : ℕ) := T (translatedRadialSpectralPoint a p j+a)-T a
  let B := translatedRadialSpectralPoint (T a)
  have hA : Measurable A := measurable_pi_iff.mpr fun j ↦
    (hMP.measurable.comp ((measurable_translatedRadialSpectralPoint a j).add_const a)).sub_const (T a)
  have hB : Measurable B := measurable_pi_iff.mpr (measurable_translatedRadialSpectralPoint (T a))
  have hEq : ∀ᵐ p ∂P, (A ∘ Prod.fst) p = (B ∘ Prod.snd) p := by
    filter_upwards [hGraphs,π.quasiMeasurePreserving.ae (ae_translatedRadialSpectralPoint_order_and_atoms a),
      τ.quasiMeasurePreserving.ae (ae_translatedRadialSpectralPoint_order_and_atoms (T a))] with p hC h₀ h₁
    exact (translatedRadialSpectralPoint_of_isometry hT hIso a p.1 p.2 hC h₀.1 h₀.2 h₁.1 h₁.2).symm
  calc
    law.map A = P.map (A ∘ Prod.fst) := by rw [← Measure.map_map hA measurable_fst,hSource]
    _ = P.map (B ∘ Prod.snd) := Measure.map_congr hEq
    _ = law.map B := by rw [← Measure.map_map hB measurable_snd,hTarget]
    _ = _ := map_law_translatedRadialSpectralPoint (T a)

def orientedRadialSpectralPoint (a u : ℂ) (p : State) (j : ℕ) : ℂ :=
  u⁻¹*translatedRadialSpectralPoint a p j

theorem measurable_orientedRadialSpectralPoint (a u : ℂ) :
    Measurable (orientedRadialSpectralPoint a u) :=
  measurable_pi_iff.mpr fun j ↦ (measurable_translatedRadialSpectralPoint a j).const_mul u⁻¹

theorem map_law_orientedRadialSpectralPoint (a u : ℂ) (hu : ‖u‖ = 1) :
    law.map (orientedRadialSpectralPoint a u) = law.map radialSpectralPoint := by
  let T := unitComplexMulLinearIsometryEquiv u⁻¹ (by rw [norm_inv,hu,inv_one])
  have he (p : State) (j : ℕ) :
      T (translatedRadialSpectralPoint a p j+a)-T a = orientedRadialSpectralPoint a u p j := by
    change u⁻¹*(translatedRadialSpectralPoint a p j+a)-u⁻¹*a = _
    rw [mul_add,add_sub_cancel_right]
    rfl
  have h := map_law_translatedRadialSpectralPoint_isometry T.toHomeomorph.isProperMap T.isometry
    T.measurePreserving a
  have hEq : (fun p j ↦ T (translatedRadialSpectralPoint a p j+a)-T a) =
      orientedRadialSpectralPoint a u := funext fun p ↦ funext (he p)
  change law.map (fun p j ↦ T (translatedRadialSpectralPoint a p j+a)-T a) = _ at h
  rwa [hEq] at h

theorem ae_orientedRadialSpectralPoint_of_ae {P : (ℕ → ℂ) → Prop} (a u : ℂ) (hu : ‖u‖ = 1)
    (hP : MeasurableSet {x | P x}) (h : ∀ᵐ p ∂law, P (radialSpectralPoint p)) :
    ∀ᵐ p ∂law, P (orientedRadialSpectralPoint a u p) := by
  have h₀ : Measurable radialSpectralPoint := measurable_pi_iff.mpr measurable_radialSpectralPoint
  have h₁ := measurable_orientedRadialSpectralPoint a u
  apply (ae_map_iff h₁.aemeasurable hP).mp
  rw [map_law_orientedRadialSpectralPoint a u hu]
  exact (ae_map_iff h₀.aemeasurable hP).mpr h

theorem ae_exists_equiv_translatedRadialSpectralPoint (a : ℂ) :
    ∀ᵐ p ∂law, ∃ e : ℕ ≃ ℕ, translatedRadialSpectralPoint a p =
      (fun j ↦ radialSpectralPoint p j-a) ∘ e := by
  filter_upwards [ae_distinct_radialSpectralPoint_distances a,ae_tendsto_radialSpectralPoint_dist_atTop a] with p h0 hE
  let s (j : ℕ) := dist (radialSpectralPoint p j) a
  let L := escapingSequenceRankLabel s
  let R := escapingSequenceRank s
  have hRL (j : ℕ) : R (L j) = j := escapingSequenceRank_rankLabel hE h0 j
  have hL : Bijective L :=
    ⟨fun i j h ↦ (hRL i).symm.trans ((congrArg R h).trans (hRL j)),
      fun j ↦ ⟨R j,escapingSequenceRank_injective hE h0 (hRL (R j))⟩⟩
  exact ⟨Equiv.ofBijective L hL,rfl⟩

end PlanarPoissonSample

end NHBandPoisson
