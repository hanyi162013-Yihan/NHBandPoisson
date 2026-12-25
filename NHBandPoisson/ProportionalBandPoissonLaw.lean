module

public import NHBandPoisson.PoissonLawDilation
public import NHBandPoisson.ProportionalBandScale
public import NHBandPoisson.PoissonPointProcessLimit

/-! A spectrum at its own unfolding can be put on the unfolding of a
larger matrix. Its Poisson intensity is its fraction of the sites. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal CompactlySupported

namespace NHBandPoisson

def inverseSqrtScale (p : Ioi (0:ℝ)) : Ioi (0:ℝ) :=
  ⟨(Real.sqrt (p:ℝ))⁻¹,inv_pos.mpr (Real.sqrt_pos_of_pos p.property)⟩

theorem continuous_inverseSqrtScale : Continuous inverseSqrtScale :=
  ((continuous_subtype_val.sqrt).inv₀
    (fun p : Ioi (0:ℝ) ↦ (Real.sqrt_pos_of_pos p.property).ne')).subtype_mk _

def proportionalPlanarPoissonLaw (p : Ioi (0:ℝ)) : ProbabilityMeasure PlanarVagueMeasure :=
  dilatedPlanarLaw (inverseSqrtScale p) unitPlanarPoissonLaw

theorem integral_proportionalPlanarPoissonLaw_laplace (p : Ioi (0:ℝ)) (f : PlanarLaplaceTest) :
    (∫ x,(PlanarVagueMeasure.laplace x f : ℝ) ∂proportionalPlanarPoissonLaw p)=
      Real.exp (-((p:ℝ)*(∫ z,1-Real.exp (-f.val z)))) := by
  have he : (((inverseSqrtScale p:ℝ)^2)⁻¹)=(p:ℝ) := by
    change (((Real.sqrt (p:ℝ))⁻¹)^2)⁻¹=_
    rw [inv_pow,inv_inv,Real.sq_sqrt p.property.le]
  exact (integral_dilatedUnitPlanarPoissonLaw_laplace _ f).trans (by rw [he])

theorem dilatedPlanarLaw_scaledBandSpectralPointProcessLaw {W L : ℕ}
    (μ : Measure (BandMatrix W L)) [IsProbabilityMeasure μ] (r : Ioi (0:ℝ)) (s : ℝ) (z : ℂ) :
    dilatedPlanarLaw r (scaledBandSpectralPointProcessLaw μ s z)=
      scaledBandSpectralPointProcessLaw μ ((r:ℝ)*s) z := by
  let X (A : BandMatrix W L) (j : Fin (Fintype.card (Site W L))) :=
    (s:ℂ)*(orderedEigenvalues A j-z)
  have hX : Measurable X := Measurable.of_eval fun j ↦
    ((measurable_orderedEigenvalues.eval (a:=j)).sub_const z).const_mul _
  apply ProbabilityMeasure.toMeasure_injective
  change (μ.map (PlanarVagueMeasure.ofFinite ∘ X)).map (PlanarVagueMeasure.dilate r)=_
  rw [Measure.map_map (PlanarVagueMeasure.continuous_dilate_fixed r).measurable
    (PlanarVagueMeasure.continuous_ofFinite.measurable.comp hX)]
  change μ.map (PlanarVagueMeasure.dilate r ∘ (PlanarVagueMeasure.ofFinite ∘ X))=
    μ.map (fun A ↦ PlanarVagueMeasure.ofFinite (fun j ↦ (((r:ℝ)*s:ℝ):ℂ)*(orderedEigenvalues A j-z)))
  congr 1
  funext A
  change PlanarVagueMeasure.dilate r (PlanarVagueMeasure.ofFinite (X A))=_
  unfold PlanarVagueMeasure.dilate
  rw [PlanarVagueMeasure.mapProper_ofFinite]
  congr 1
  funext j
  change (r:ℝ) • ((s:ℂ)*(orderedEigenvalues A j-z))=_
  rw [Complex.real_smul,Complex.ofReal_mul,mul_assoc]

theorem inverseSqrtScale_mul_sqrt_of_proportion {N M : ℕ}
    (hN : 0<N) (hM : 0<M) (ν : ℝ) :
    let p : Ioi (0:ℝ) := ⟨(M:ℝ)/(N:ℝ),div_pos (by exact_mod_cast hM) (by exact_mod_cast hN)⟩
    (inverseSqrtScale p:ℝ)*Real.sqrt ((M:ℝ)*ν)=Real.sqrt ((N:ℝ)*ν) := by
  intro p
  have hNr : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  have he : (p:ℝ)*((N:ℝ)*ν)=(M:ℝ)*ν := by
    change ((M:ℝ)/(N:ℝ))*((N:ℝ)*ν)=_
    field_simp
  rw [← he,Real.sqrt_mul p.property.le]
  change ((Real.sqrt (p:ℝ))⁻¹)*(Real.sqrt (p:ℝ)*Real.sqrt ((N:ℝ)*ν))=_
  rw [← mul_assoc,inv_mul_cancel₀ (Real.sqrt_pos_of_pos p.property).ne',one_mul]

theorem tendsto_scaledBandSpectrum_of_proportion
    (μ : ∀ W L : ℕ,Measure (BandMatrix W L)) [∀ W L,IsProbabilityMeasure (μ W L)]
    (W L : ℕ → ℕ) (N : ℕ → ℕ) (hN : ∀ n,0<N n) (hM : ∀ n,0<W n*L n)
    (ν : ℕ → ℝ) (z : ℕ → ℂ) {p : Ioi (0:ℝ)}
    (hP : Tendsto (fun n ↦ ((W n*L n:ℕ):ℝ)/(N n:ℝ)) atTop (𝓝 (p:ℝ)))
    (hOwn : Tendsto (fun n ↦ scaledBandSpectralPointProcessLaw (μ (W n) (L n))
      (Real.sqrt (((W n*L n:ℕ):ℝ)*ν n)) (z n)) atTop (𝓝 unitPlanarPoissonLaw)) :
    Tendsto (fun n ↦ scaledBandSpectralPointProcessLaw (μ (W n) (L n))
      (Real.sqrt ((N n:ℝ)*ν n)) (z n)) atTop (𝓝 (proportionalPlanarPoissonLaw p)) := by
  let r (n : ℕ) : Ioi (0:ℝ) :=
    ⟨((W n*L n:ℕ):ℝ)/(N n:ℝ),div_pos (by exact_mod_cast hM n) (by exact_mod_cast hN n)⟩
  have hR : Tendsto r atTop (𝓝 p) := tendsto_subtype_rng.mpr hP
  have hD : Tendsto (fun n ↦ inverseSqrtScale (r n)) atTop (𝓝 (inverseSqrtScale p)) :=
    continuous_inverseSqrtScale.continuousAt.tendsto.comp hR
  refine (tendsto_dilatedPlanarLaw hD hOwn).congr' (Eventually.of_forall fun n ↦ ?_)
  rw [dilatedPlanarLaw_scaledBandSpectralPointProcessLaw,
    inverseSqrtScale_mul_sqrt_of_proportion (hN n) (hM n) (ν n)]

end NHBandPoisson
