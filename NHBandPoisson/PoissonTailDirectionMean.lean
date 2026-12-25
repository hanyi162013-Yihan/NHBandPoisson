module

public import NHBandPoisson.PoissonTailSample
public import NHBandPoisson.PoissonUnfoldedOpenWindowMean

/-! Integration of the reweighted participation ratio against the
ordinary open eigenpair counting law. Independence of the block
directions and the profile gives a bound of two per eigenvalue. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

theorem probeDirection_mean (m : ℕ) {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p.1 * ENNReal.ofReal (probeDirectionCost p.2)
      ∂openRightEigenpairCountingMeasure (m+1) n) ≤
      ENNReal.ofReal 2 * ∫⁻ p, f p.1 ∂openRightEigenpairCountingMeasure (m+1) n := by
  let μ := openRightEigenpairCountingMeasure (m+1) n
  let P := spectralAndBlockMasses (W:=m+1) (L:=n)
  let J (p : EigenpairMark (m+1) n) := (P p, eigenlineCoordinateShares p.2)
  let κ := blockCoordinateShareLaw (m+1) n
  let H (x : (ℂ × (Fin n → ℝ)) × (Fin n → Fin (m+1) → ℝ)) :=
    f x.1.1 * (ENNReal.ofReal ((m:ℝ)+1) * ENNReal.ofReal
      (siteIPRFromBlockShares (probeDirectionScale x.1.2) x.2))
  have hP : Measurable P := measurable_spectralAndBlockMasses
  have hJ : Measurable J := hP.prodMk (measurable_eigenlineCoordinateShares.comp measurable_snd)
  have hH : Measurable H := (hf.comp (measurable_fst.comp measurable_fst)).mul
    (measurable_const.mul (measurable_siteIPRFromBlockShares.comp
      ((measurable_probeDirectionScale.comp (measurable_snd.comp measurable_fst)).prodMk
        measurable_snd)).ennreal_ofReal)
  have hmap : μ.map J = (μ.map P).prod κ :=
    map_openRightEigenpairCountingMeasure_blockCoordinateShares (Nat.succ_pos m)
  have he (p : EigenpairMark (m+1) n) :
      f p.1 * ENNReal.ofReal (probeDirectionCost p.2) = H (J p) := by
    rw [probeDirectionCost,ENNReal.ofReal_mul (Nat.cast_nonneg _),Nat.cast_add,Nat.cast_one]
    rfl
  have ht (x : ℂ × (Fin n → ℝ)) : (∫⁻ u, H (x,u) ∂κ) ≤ ENNReal.ofReal 2 * f x.1 := by
    let g (u : Fin n → Fin (m+1) → ℝ) :=
      ENNReal.ofReal (siteIPRFromBlockShares (probeDirectionScale x.2) u)
    have hg : Measurable g := (measurable_siteIPRFromBlockShares.comp
      (measurable_const.prodMk measurable_id)).ennreal_ofReal
    change (∫⁻ u, f x.1 * (ENNReal.ofReal ((m:ℝ)+1) * g u) ∂κ) ≤ _
    have hm : Measurable (fun u ↦ ENNReal.ofReal ((m:ℝ)+1) * g u) := measurable_const.mul hg
    rw [lintegral_const_mul _ hm,lintegral_const_mul _ hg,mul_comm _ (f x.1)]
    apply mul_le_mul_right
    unfold g κ
    rw [lintegral_blockCoordinateShareLaw_siteIPRFromBlockShares,← mul_assoc]
    refine (mul_le_of_le_one_right zero_le (ENNReal.ofReal_le_one.mpr
      (probeDirectionScale_sum _))).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : (0:ℝ)<m+2)]
    linarith
  simp_rw [he]
  change (∫⁻ p, H (J p) ∂μ) ≤ ENNReal.ofReal 2 * ∫⁻ p, f (P p).1 ∂μ
  have hf' : Measurable (fun x : ℂ × (Fin n → ℝ) ↦ f x.1) := hf.comp measurable_fst
  rw [← lintegral_map hH hJ,hmap,lintegral_prod H hH.aemeasurable,
    ← lintegral_map hf' hP,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono ht

theorem probeSampleDirection_disk (hW : 0<W) (z : ℂ) (r : ℝ) :
    (∫⁻ p in openSpectralDiskEvent z r,ENNReal.ofReal (probeSampleDirection p)
      ∂openSpectralCountingLaw W n) ≤ ENNReal.ofReal 2 * expectedSpectrum (openMatrixLaw W n) (ball z r) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hW.ne'
  let f : ℂ → ℝ≥0∞ := (ball z r).indicator (fun _ ↦ 1)
  have hf : Measurable f := measurable_const.indicator measurableSet_ball
  have hl (F : EigenpairMark (m+1) n → ℝ≥0∞) (hF : Measurable F) :
      (∫⁻ p,F p ∂openRightEigenpairCountingMeasure (m+1) n) =
        ∫⁻ A,∑ j,F (indexedRightEigenpair j A) ∂openMatrixLaw (m+1) n := by
    have hM (j : Fin (Fintype.card (Site (m+1) n))) : Measurable (fun A ↦ F (indexedRightEigenpair j A)) :=
      hF.comp (measurable_indexedRightEigenpair j)
    rw [openRightEigenpairCountingMeasure,lintegral_finsetSum_measure,
      lintegral_finsetSum _ fun j _ ↦ hM j]
    exact Finset.sum_congr rfl fun j _ ↦ lintegral_map hF (measurable_indexedRightEigenpair j)
  have h := probeDirection_mean (n:=n) m hf
  rw [hl (fun p ↦ f p.1 * ENNReal.ofReal (probeDirectionCost p.2)) ((hf.comp measurable_fst).mul (measurable_probeDirectionCost.comp measurable_snd).ennreal_ofReal),
    hl (fun p ↦ f p.1) (hf.comp measurable_fst)] at h
  have he : expectedSpectrum (openMatrixLaw (m+1) n) (ball z r) =
      ∫⁻ A,∑ j,f (orderedEigenvalues A j) ∂openMatrixLaw (m+1) n := by
    rw [← lintegral_expectedSpectrum _ hf,lintegral_indicator measurableSet_ball,setLIntegral_one]
  rw [he,lintegral_poissonSampleDisk z r measurable_probeSampleDirection.ennreal_ofReal]
  refine le_trans (le_of_eq ?_) h
  apply lintegral_congr
  intro A
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : orderedEigenvalues A j ∈ ball z r
  · have ha : (A,j) ∈ openSpectralDiskEvent z r := hj
    rw [indicator_of_mem ha]
    unfold f indexedRightEigenpair
    dsimp only
    rw [indicator_of_mem hj,one_mul]
    rfl
  · have ha : (A,j) ∉ openSpectralDiskEvent z r := hj
    rw [indicator_of_notMem ha]
    unfold f indexedRightEigenpair
    dsimp only
    rw [indicator_of_notMem hj,zero_mul]

theorem probeSampleDirection_disk_le (hW : 0<W) (hn : 0<n)
    {z : ℂ} {r D : ℝ} (hD : 0≤D)
    (hd : ∀ w ∈ ball z r, finiteOpenDensity W n w ≤ ENNReal.ofReal D) :
    (∫⁻ p in openSpectralDiskEvent z r,ENNReal.ofReal (probeSampleDirection p)
      ∂openSpectralCountingLaw W n) ≤
      ENNReal.ofReal (2*D*((W*n:ℕ):ℝ)) * volume (ball z r) := by
  refine (probeSampleDirection_disk hW z r).trans ?_
  rw [expectedSpectrum_open_eq_density hW hn,withDensity_apply _ measurableSet_ball]
  have hh : ∀ᵐ w ∂(volume : Measure ℂ).restrict (ball z r),
      ((W*n:ℕ):ℝ≥0∞)*finiteOpenDensity W n w ≤ ((W*n:ℕ):ℝ≥0∞)*ENNReal.ofReal D := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
    exact mul_le_mul_right (hd w hw) _
  refine (mul_le_mul_right (lintegral_mono_ae hh) _).trans_eq ?_
  rw [lintegral_const,Measure.restrict_apply_univ,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),ENNReal.ofReal_natCast]
  ac_rfl

end NHBandPoisson

