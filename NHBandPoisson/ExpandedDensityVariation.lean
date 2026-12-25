module

public import NHBandPoisson.ExpandedMeanDensity
public import NHBandPoisson.OpenDensityLocalVariation
public import NHBandPoisson.RingDensityLocalVariation

/-! Lemma 5.1 in the expanded paper. On the microscopic disk the
density average is exactly the expected number of eigenvalues divided
by π. This gives a global finite-size bound even for the shortest rings. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


def expandedMicroscopicRadius (m : ℕ) : ℝ := 1 / Real.sqrt m

/-- Density variation and value in terms of the very same disk. -/
def ExpandedLocalVariation (μ : Measure (BandMatrix W n)) (d : ℂ → ℝ) : Prop :=
  ∀ z : ℂ,
    let m := W*n
    let avg := densityBallMean d z (expandedMicroscopicRadius m)
    avg = (∫ A, (eigenvalueCountIn A (ball z (expandedMicroscopicRadius m)):ℝ) ∂μ) / Real.pi ∧
    avg ≤ (m:ℝ) / Real.pi ∧
    d z ≤ (8*Real.exp 24/3)*avg ∧
    ∀ u : ℂ, ‖u‖ ≤ 1/(2*Real.sqrt m) →
      |d (z+u)-d z| ≤ (992*Real.exp 24/3)*(Real.sqrt m*‖u‖)*avg

theorem expandedMicroscopicRadius_sq {m : ℕ} :
    expandedMicroscopicRadius m ^ 2 = 1 / (m:ℝ) := by
  rw [expandedMicroscopicRadius,div_pow,one_pow,Real.sq_sqrt (by positivity)]

private theorem expanded_variation (μ : Measure (BandMatrix W n)) [IsProbabilityMeasure μ]
    (d : ℂ → ℝ) (hw : 0 < W) (hn : 0 < n)
    (he : ∀ U : Set ℂ, MeasurableSet U →
      (∫ A, (eigenvalueCountIn A U:ℝ) ∂μ) = ((W*n:ℕ):ℝ)*(∫ z in U,d z))
    (hv : ∀ z : ℂ, ∀ R : ℝ, 0 < R → ((W*n:ℕ):ℝ)*R^2 ≤ 4 →
      ∀ u : ℂ, ‖u‖ ≤ R/2 →
      d z ≤ (8*Real.exp 24/3)*densityBallMean d z R ∧
      |d (z+u)-d z| ≤ (992*Real.exp 24/3)*(‖u‖/R)*densityBallMean d z R) :
    ExpandedLocalVariation μ d := by
  classical
  intro z m avg
  have hm : 0 < (m:ℝ) := by unfold m; positivity
  have hR : 0 < expandedMicroscopicRadius m := by unfold expandedMicroscopicRadius; positivity
  have hs : (m:ℝ) * expandedMicroscopicRadius m ^ 2 ≤ 4 := by
    rw [expandedMicroscopicRadius_sq,mul_one_div_cancel hm.ne']
    norm_num
  have H := hv z _ hR hs
  refine ⟨?_,?_,(H 0 (by rw [norm_zero]; positivity)).1,?_⟩
  · rw [he _ measurableSet_ball]
    unfold avg densityBallMean
    rw [expandedMicroscopicRadius_sq]
    change _ = (m:ℝ)*_ / Real.pi
    field_simp
  · let U := ball z (expandedMicroscopicRadius m)
    have hb : (∫ A, (eigenvalueCountIn A U:ℝ) ∂μ) ≤ (m:ℝ) := by
      have hh (A : BandMatrix W n) : (eigenvalueCountIn A U:ℝ) ≤ (m:ℝ) := by
        have hcard : (Finset.univ : Finset (Fin (Fintype.card (Site W n)))).card = m := by
          simp [m,Site,Nat.mul_comm]
        exact_mod_cast (show eigenvalueCountIn A U ≤ m from
          (Finset.card_filter_le _ _).trans_eq hcard)
      simpa using integral_mono (integrable_eigenvalueCountIn_real μ measurableSet_ball)
        (integrable_const (m:ℝ)) hh
    rw [he U measurableSet_ball] at hb
    unfold avg densityBallMean
    rw [expandedMicroscopicRadius_sq,show Real.pi * (1/(m:ℝ)) = Real.pi / m by ring,
      div_div_eq_mul_div, mul_comm]
    exact div_le_div_of_nonneg_right hb Real.pi_pos.le
  · intro u hu
    have he' : 1/(2*Real.sqrt m) = expandedMicroscopicRadius m / 2 := by
      unfold expandedMicroscopicRadius
      ring
    rw [he'] at hu
    have ht : ‖u‖ / expandedMicroscopicRadius m = Real.sqrt m * ‖u‖ := by
      rw [expandedMicroscopicRadius,one_div,div_inv_eq_mul,mul_comm]
    exact (H u hu).2.trans_eq (by rw [ht])

theorem expanded_lemma5_1_ring (hw : 0<W) (hn : 4≤n) :
    ExpandedLocalVariation (matrixLaw W n) (fun z ↦ (finiteRingDensity W n z).toReal) :=
  expanded_variation _ _ hw (by omega) (fun _ ↦ expanded_mean_density hw (by omega))
    fun z _ hr hs _ ↦ finiteRingDensity_local_variation hw hn z hr hs

theorem expanded_lemma5_1_open (hw : 0<W) (hn : 0<n) :
    ExpandedLocalVariation (openMatrixLaw W n) (fun z ↦ (finiteOpenDensity W n z).toReal) :=
  expanded_variation _ _ hw hn (fun _ hU ↦ integral_eigenvalueCountIn_eq_density _ hU
    ((measurable_gaussianSpectrumDensity _ _).const_mul _) (finiteOpenDensity_ne_top hw hn)
    (expectedSpectrum_openMatrixLaw_apply hw hn hU))
    fun z _ hr hs _ ↦ finiteOpenDensity_local_variation hw hn z hr hs

def expandedDensityScale : ℝ := (8*Real.exp 24/3) / Real.pi

theorem expandedDensityScale_pos : 0 < expandedDensityScale := by
  unfold expandedDensityScale
  positivity

theorem ExpandedLocalVariation.le {μ : Measure (BandMatrix W n)} {d : ℂ → ℝ}
    (h : ExpandedLocalVariation μ d) (z : ℂ) :
    d z ≤ expandedDensityScale * ((W*n:ℕ):ℝ) := by
  have hm := (h z).2
  refine hm.2.1.trans ((mul_le_mul_of_nonneg_left hm.1 (by positivity)).trans_eq ?_)
  unfold expandedDensityScale
  ring

theorem expanded_density_bound_sites {m : ℕ} (hw : 0<W) (hd : W ∣ m) (hm : 4*W ≤ m)
    (z : ℂ) :
    (finiteRingDensity W (m/W) z).toReal ≤ expandedDensityScale * (m:ℝ) := by
  have h := (expanded_lemma5_1_ring hw ((Nat.le_div_iff_mul_le hw).mpr hm)).le z
  rwa [Nat.mul_div_cancel' hd] at h

end NHBandPoisson

