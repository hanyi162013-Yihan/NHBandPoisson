module

public import NHBandPoisson.CircleMassCovarianceFourierSeries

/-! The discrete Fourier coordinates of the mass vector converge
to the Fourier coordinates of the periodic continuum profile. -/

@[expose] public noncomputable section

open AddCircle Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

def intervalMassFourierIntegrand (j : ℤ) (f : C(unitInterval, ℝ)) : C(unitInterval, ℂ) :=
  ((fourier (-j) : C(UnitAddCircle, ℂ)).comp
    ⟨fun t : unitInterval ↦ ((t:ℝ):UnitAddCircle),
      (AddCircle.continuous_mk' (1:ℝ)).comp continuous_subtype_val⟩) *
    ((⟨Complex.ofReal,Complex.continuous_ofReal⟩ : C(ℝ, ℂ)).comp (f-1))

theorem continuous_intervalMassFourierIntegrand (j : ℤ) : Continuous (intervalMassFourierIntegrand j) := by
  apply continuous_const.mul
  exact ((⟨Complex.ofReal,Complex.continuous_ofReal⟩ : C(ℝ, ℂ)).continuous_postcomp).comp
    (continuous_id.sub continuous_const)

def complexPathMean (L : C(unitInterval, ℝ) →L[ℝ] ℝ) (f : C(unitInterval, ℂ)) : ℂ :=
  (L ((⟨Complex.re,Complex.continuous_re⟩ : C(ℂ, ℝ)).comp f):ℂ) +
    (L ((⟨Complex.im,Complex.continuous_im⟩ : C(ℂ, ℝ)).comp f):ℂ)*Complex.I

theorem continuous_complexPathMean (L : C(unitInterval, ℝ) →L[ℝ] ℝ) :
    Continuous (complexPathMean L) := by
  unfold complexPathMean
  apply Continuous.add
  · exact Complex.continuous_ofReal.comp (L.continuous.comp
      (⟨Complex.re,Complex.continuous_re⟩ : C(ℂ, ℝ)).continuous_postcomp)
  · exact (Complex.continuous_ofReal.comp (L.continuous.comp
      (⟨Complex.im,Complex.continuous_im⟩ : C(ℂ, ℝ)).continuous_postcomp)).mul_const _

def ringGridMassFourierCoordinate (ℓ : ℕ) (j : ℤ) (f : C(unitInterval, ℝ)) : ℂ :=
  complexPathMean (ringPathSiteMean ℓ) (intervalMassFourierIntegrand j f)

def intervalMassFourierCoordinate (j : ℤ) (f : C(unitInterval, ℝ)) : ℂ :=
  complexPathMean unitIntervalPathMean (intervalMassFourierIntegrand j f)

theorem continuous_ringGridMassFourierCoordinate (ℓ : ℕ) (j : ℤ) :
    Continuous (ringGridMassFourierCoordinate ℓ j) :=
  (continuous_complexPathMean _).comp (continuous_intervalMassFourierIntegrand j)

theorem continuous_intervalMassFourierCoordinate (j : ℤ) : Continuous (intervalMassFourierCoordinate j) :=
  (continuous_complexPathMean _).comp (continuous_intervalMassFourierIntegrand j)

theorem tendsto_ringGridMassFourierCoordinate_of_tendsto
    (ℓ : ℕ → ℕ) (hℓ : ∀ n, 0 < ℓ n) (hLen : Tendsto ℓ atTop atTop) (j : ℤ)
    {f : ℕ → C(unitInterval, ℝ)} {g : C(unitInterval, ℝ)} (hF : Tendsto f atTop (𝓝 g)) :
    Tendsto (fun n ↦ ringGridMassFourierCoordinate (ℓ n) j (f n)) atTop
      (𝓝 (intervalMassFourierCoordinate j g)) := by
  have hA := ((continuous_intervalMassFourierIntegrand j).tendsto g).comp hF
  let R (h : C(unitInterval, ℂ)) := (⟨Complex.re,Complex.continuous_re⟩ : C(ℂ, ℝ)).comp h
  let I (h : C(unitInterval, ℂ)) := (⟨Complex.im,Complex.continuous_im⟩ : C(ℂ, ℝ)).comp h
  have hR : Continuous R := (⟨Complex.re,Complex.continuous_re⟩ : C(ℂ, ℝ)).continuous_postcomp
  have hI : Continuous I := (⟨Complex.im,Complex.continuous_im⟩ : C(ℂ, ℝ)).continuous_postcomp
  have h₁ := tendsto_ringPathSiteMean_of_tendsto ℓ hℓ hLen ((hR.tendsto _).comp hA)
  have h₂ := tendsto_ringPathSiteMean_of_tendsto ℓ hℓ hLen ((hI.tendsto _).comp hA)
  exact ((Complex.continuous_ofReal.tendsto _).comp h₁).add
    (((Complex.continuous_ofReal.tendsto _).comp h₂).mul_const Complex.I)

theorem complexPathMean_ringPathSiteMean_eq_sum (ℓ : ℕ) (f : C(unitInterval, ℂ)) :
    complexPathMean (ringPathSiteMean ℓ) f = ((ℓ:ℝ)⁻¹) • ∑ b : Fin ℓ, f (quadraticRingSiteTime b) := by
  apply Complex.ext <;>
    simp [complexPathMean,ringPathSiteMean_apply,div_eq_mul_inv,Complex.real_smul,
      Complex.mul_re,Complex.mul_im,mul_comm]

theorem complexPathMean_unitIntervalPathMean_eq_integral (f : C(unitInterval, ℂ)) :
    complexPathMean unitIntervalPathMean f = ∫ t, f (projIcc 0 1 zero_le_one t) ∂unitIntervalUniformReal := by
  let F (t : ℝ) := f (projIcc 0 1 zero_le_one t)
  have hF : Integrable F unitIntervalUniformReal :=
    (f.continuous.comp continuous_projIcc).continuousOn.integrableOn_compact isCompact_Icc
  have hr : (∫ t, (F t).re ∂unitIntervalUniformReal) = (∫ t, F t ∂unitIntervalUniformReal).re := integral_re hF
  have hi : (∫ t, (F t).im ∂unitIntervalUniformReal) = (∫ t, F t ∂unitIntervalUniformReal).im := integral_im hF
  apply Complex.ext <;>
    simp [complexPathMean,unitIntervalPathMean_eq_integral,Complex.mul_re,Complex.mul_im,← hr,← hi,F]

theorem intervalMassFourierCoordinate_eq_circle {f : C(unitInterval, ℝ)}
    (hf : f 1 = f 0) (j : ℤ) :
    intervalMassFourierCoordinate j f = circleMassFourierCoordinate j (ringPeriodicPath f) := by
  unfold intervalMassFourierCoordinate circleMassFourierCoordinate fourierCoeff
  rw [complexPathMean_unitIntervalPathMean_eq_integral,integral_haarAddCircle,inv_one,one_smul,
    ← UnitAddCircle.integral_preimage 0,zero_add]
  change (∫ t in Icc (0:ℝ) 1, intervalMassFourierIntegrand j f (projIcc 0 1 zero_le_one t)) =
      ∫ t in Ioc (0:ℝ) 1, fourier (-j) (t:UnitAddCircle) •
        ((ringPeriodicPath f (t:UnitAddCircle)-1:ℝ):ℂ)
  rw [integral_Icc_eq_integral_Ico,← integral_Ico_eq_integral_Ioc]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ico] with t ht
  let u : unitInterval := ⟨t,⟨ht.1,ht.2.le⟩⟩
  have he : projIcc 0 1 zero_le_one t = u := projIcc_of_mem _ u.property
  rw [he]
  change fourier (-j) (t:UnitAddCircle)*((f u-1:ℝ):ℂ) =
    fourier (-j) (t:UnitAddCircle)*((ringPeriodicPath f ((u:ℝ):UnitAddCircle)-1:ℝ):ℂ)
  rw [ringPeriodicPath_apply_coe_of_loop f hf u]

end NHBandPoisson
