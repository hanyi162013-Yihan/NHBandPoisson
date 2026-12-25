module

public import NHBandPoisson.RadialAreaPoissonProcess
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! In area and direction coordinates, planar Lebesgue measure
factors as unit-rate Lebesgue measure and normalized angular measure. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Function
open scoped ENNReal

namespace NHBandPoisson

abbrev PlanarDirection := sphere (0:ℂ) 1

def directionAtZero : PlanarDirection := ⟨1,by simp [mem_sphere,dist_zero_right]⟩

def planarDirection : ℂ → PlanarDirection :=
  (Subtype.val : ({0}ᶜ : Set ℂ) → ℂ).extend
    (fun z ↦ (homeomorphUnitSphereProd ℂ z).1) (fun _ ↦ directionAtZero)

theorem measurable_planarDirection : Measurable planarDirection :=
  (MeasurableEmbedding.subtype_coe (measurableSet_singleton (0:ℂ)).compl).measurable_extend
    ((homeomorphUnitSphereProd ℂ).continuous.fst.measurable) measurable_const

theorem planarDirection_subtype_val (z : ({0}ᶜ : Set ℂ)) :
    planarDirection z.val=(homeomorphUnitSphereProd ℂ z).1 :=
  Subtype.val_injective.extend_apply _ _ _

def radialDirectionCoordinates (z : ℂ) : PlanarDirection × ℝ :=
  (planarDirection z,radialArea z)

theorem measurable_radialDirectionCoordinates : Measurable radialDirectionCoordinates :=
  measurable_planarDirection.prodMk continuous_radialArea.measurable

def unitDirectionSurface : Measure PlanarDirection :=
  (volume : Measure ℂ).toSphere

instance : IsFiniteMeasure unitDirectionSurface := by
  unfold unitDirectionSurface
  infer_instance

theorem unitDirectionSurface_univ_ne_zero : unitDirectionSurface univ≠0 := by
  rw [ne_eq,Measure.measure_univ_eq_zero]
  exact (volume : Measure ℂ).toSphere_ne_zero

def uniformPlanarDirectionLaw : Measure PlanarDirection :=
  (unitDirectionSurface univ)⁻¹ • unitDirectionSurface

instance : IsProbabilityMeasure uniformPlanarDirectionLaw := by
  constructor
  rw [uniformPlanarDirectionLaw,Measure.smul_apply,smul_eq_mul,
    ENNReal.inv_mul_cancel unitDirectionSurface_univ_ne_zero (measure_ne_top _ _)]

private def areaOfPositiveRadius (r : Ioi (0:ℝ)) : ℝ := Real.pi*(r:ℝ)^2

theorem volume_map_radialDirectionCoordinates :
    (volume : Measure ℂ).map radialDirectionCoordinates=uniformPlanarDirectionLaw.prod radialAreaLebesgue := by
  let X := ({0}ᶜ : Set ℂ)
  let v : X → ℂ := Subtype.val
  let hV : MeasurableEmbedding v := MeasurableEmbedding.subtype_coe (measurableSet_singleton (0:ℂ)).compl
  let μ := (volume : Measure ℂ).comap v
  have hW : μ.map v=(volume : Measure ℂ) := by
    rw [hV.map_comap,Subtype.range_coe]
    apply Measure.restrict_eq_self_of_ae_mem
    apply ae_iff.mpr
    have hZero : {z : ℂ | ¬z∈({0}ᶜ : Set ℂ)}=({0}:Set ℂ) := by ext z; simp
    rw [hZero]
    exact measure_singleton (0:ℂ)
  let H := homeomorphUnitSphereProd ℂ
  let T := areaOfPositiveRadius
  let τ := (Measure.volumeIoiPow 1).map T
  have hT : Measurable T := by unfold T areaOfPositiveRadius; fun_prop
  have hH : μ.map H=unitDirectionSurface.prod (Measure.volumeIoiPow 1) := by
    simpa only [μ,v,H,unitDirectionSurface,Complex.finrank_real_complex,show (2:ℕ)-1=1 by decide] using
      ((volume : Measure ℂ).measurePreserving_homeomorphUnitSphereProd).map_eq
  let F : PlanarDirection × Ioi (0:ℝ) → PlanarDirection × ℝ := Prod.map id T
  have hF : Measurable F := measurable_id.prodMap hT
  have he : radialDirectionCoordinates ∘ v=F ∘ H := by
    funext z
    apply Prod.ext
    · exact planarDirection_subtype_val z
    · change radialArea z.val = Real.pi * ((H z).2 : ℝ)^2
      rw [homeomorphUnitSphereProd_apply_snd_coe]
      rfl
  have hProduct : (volume : Measure ℂ).map radialDirectionCoordinates=unitDirectionSurface.prod τ := by
    rw [← hW,Measure.map_map measurable_radialDirectionCoordinates hV.measurable,he,
      ← Measure.map_map hF H.measurable,hH]
    change (unitDirectionSurface.prod (Measure.volumeIoiPow 1)).map (Prod.map id T)=_
    rw [← Measure.map_prod_map _ _ measurable_id hT,Measure.map_id]
  have hArea : radialAreaLebesgue=(unitDirectionSurface univ) • τ := by
    have h := congrArg (fun m : Measure (PlanarDirection × ℝ) ↦ m.map Prod.snd) hProduct
    rw [Measure.map_map measurable_snd measurable_radialDirectionCoordinates,Measure.map_snd_prod] at h
    exact volume_map_radialArea.symm.trans h
  rw [hProduct,hArea,uniformPlanarDirectionLaw,Measure.prod_smul_right,Measure.prod_smul_left,
    smul_smul,ENNReal.mul_inv_cancel unitDirectionSurface_univ_ne_zero (measure_ne_top _ _),one_smul]

end NHBandPoisson
