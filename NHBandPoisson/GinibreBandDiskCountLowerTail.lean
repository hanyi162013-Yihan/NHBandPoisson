module

public import NHBandPoisson.GinibreReferenceDiskCountLowerTail
public import NHBandPoisson.RingGinibreMicroscopicLimit
public import NHBandPoisson.PoissonWindowCountLimit

/-! The reference disk lower tail transfers to the original band
eigenvalue count uniformly over bulk centers. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson

theorem restricted_scaledBandSpectralLaw_countBelow_eq {W L : ℕ}
    (μ : Measure (BandMatrix W L)) [IsProbabilityMeasure μ]
    (s : ℝ) (a : ℂ) (B : Set ℂ) (hB : MeasurableSet B) (m : ℕ) :
    ((scaledBandSpectralPointProcessLaw μ s a : Measure PlanarVagueMeasure).map (fun p ↦ p.restrict B)).real
      (ginibreWindowCountBelow m)=
      μ.real {A | scaledBandWindowCount s a B A<m} := by
  let X (A : BandMatrix W L) (i : BandEigenvalueIndex W L) := (s:ℂ)*(orderedEigenvalues A i-a)
  let F (p : PlanarVagueMeasure) := p.restrict B
  let G (A : BandMatrix W L) := PlanarVagueMeasure.ofFinite (X A)
  have hX : Measurable X := measurable_pi_iff.mpr fun i ↦
    ((measurable_orderedEigenvalues.eval (a:=i)).sub_const a).const_mul (s:ℂ)
  have hG : Measurable G := PlanarVagueMeasure.continuous_ofFinite.measurable.comp hX
  have hF : Measurable F := PlanarVagueMeasure.measurable_restrict hB
  change ((μ.map G).map F).real (ginibreWindowCountBelow m)=_
  rw [Measure.map_map hF hG,Measure.real,Measure.map_apply (hF.comp hG) (measurableSet_ginibreWindowCountBelow m)]
  have hSet : (F∘G) ⁻¹' ginibreWindowCountBelow m={A | scaledBandWindowCount s a B A<m} := by
    ext A
    change ((G A).measure.restrict B).real univ<(m:ℝ) ↔ scaledBandWindowCount s a B A<m
    rw [Measure.real,Measure.restrict_apply_univ]
    change ((PlanarVagueMeasure.ofFinite (X A)).measure B).toReal<(m:ℝ) ↔ _
    rw [measure_ofFinite_eq_windowCount (X A) hB,ENNReal.toReal_natCast]
    exact Nat.cast_lt
  rw [hSet]
  rfl

theorem eventually_uniform_ginibreBandDiskCountBelow_le {W L : ℕ→ℕ} {δ : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1)
    (hWide : Tendsto (fun n ↦ (W n:ℝ)/ginibreUnfoldingScale (W n) (L n)) atTop atTop)
    (hL : ∀ᶠ n in atTop,3≤L n) (R : ℝ) (hR : 0≤R) (m : ℕ) (hm : (m:ℝ)<R^2)
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n in atTop,∀ a∈bulk δ,
      (matrixLaw (W n) (L n)).real {A | scaledBandWindowCount (ginibreUnfoldingScale (W n) (L n))
        a (closedBall (0:ℂ) R) A<m}≤R^2/(R^2-(m:ℝ))^2+ε := by
  let B := closedBall (0:ℂ) R
  have hB : MeasurableSet B := isClosed_closedBall.measurableSet
  have hBd : Bornology.IsBounded B := isBounded_closedBall
  filter_upwards [theorem1_5_ringGinibreReferenceVariation hδ hδ' hWide hL hB hBd hε] with n hn a ha
  have h := hn a ha (ginibreWindowCountBelow m) (measurableSet_ginibreWindowCountBelow m)
  rw [restricted_scaledBandSpectralLaw_countBelow_eq _ _ _ B hB m] at h
  have hGin := measureReal_ginibreReferenceDiskCountBelow_le R hR m hm
  unfold B at h
  linarith only [(abs_lt.mp h).2,hGin]

end NHBandPoisson
