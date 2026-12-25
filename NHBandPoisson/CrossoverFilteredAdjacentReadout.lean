module

public import NHBandPoisson.CrossoverAdjacentOrientedCovariance
public import NHBandPoisson.CrossoverUnrestrictedFrameFilterLaw
public import NHBandPoisson.CrossoverDriverCubicMonomial

/-! Read out two adjacent sites of the independent cyclic filters
directly from the innovations. Their covariance is the one used
in the Wick projection of the positive cubic. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Matrix

namespace NHBandPoisson

local notation "E[" L "]" => EuclideanSpace ℝ (Fin L)

def crossoverFilteredCoordinateFamily {I : Type*} {L : ℕ} (T : Finset ℕ) (w : ℕ → ℝ)
    (x : Fin L × I → ℝ) : I → E[L] :=
  fun p ↦ WithLp.toLp 2 (fun i ↦ crossoverFilteredCoordinate (finRotate L).symm T w x i p)

theorem measurable_crossoverFilteredCoordinateFamily {I : Type*} {L : ℕ} (T : Finset ℕ) (w : ℕ → ℝ) :
    Measurable (crossoverFilteredCoordinateFamily (I := I) (L := L) T w) := by
  refine Measurable.of_eval fun p ↦ (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun i ↦ ?_)
  unfold crossoverFilteredCoordinate crossoverFilteredInnovation
  fun_prop

theorem map_crossoverFilteredCoordinateFamily {I : Type*} [Fintype I] [DecidableEq I]
    {q δ : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1 - δ)
    {L : ℕ} (hL : 2 ≤ L) :
    (Measure.pi (fun _ : Fin L × I ↦ gaussianReal 0 1)).map
      (crossoverFilteredCoordinateFamily (Finset.range L) (crossoverScalarARWeight q L)) =
      Measure.pi (fun _ : I ↦ quadraticRingReferenceGaussian q 1 L) := by
  let F (x : Fin L → ℝ) := (WithLp.toLp 2
    (crossoverFilteredInnovation (finRotate L).symm (Finset.range L) (crossoverScalarARWeight q L) x) : E[L])
  let G (x : Fin L × I → ℝ) (p : I) (i : Fin L) := x (i, p)
  let H (x : I → Fin L → ℝ) (p : I) := F (x p)
  have hF : Measurable F := (PiLp.continuous_toLp 2 _).measurable.comp
    (Measurable.of_eval fun i ↦ by unfold crossoverFilteredInnovation; fun_prop)
  have hH : Measurable H := Measurable.of_eval fun p ↦ hF.comp (measurable_pi_apply p)
  have hG := (measurePreserving_curry_const (I := I) (J := Fin L) (gaussianReal 0 1)).comp
    (measurePreserving_piCongrLeft (fun _ : I × Fin L ↦ gaussianReal 0 1) (Equiv.prodComm (Fin L) I))
  have hGM : Measurable G := hG.measurable
  have hGmap : (Measure.pi (fun _ : Fin L × I ↦ gaussianReal 0 1)).map G =
      Measure.pi (fun _ : I ↦ crossoverGaussianBlockLaw L) := hG.map_eq
  change (Measure.pi (fun _ : Fin L × I ↦ gaussianReal 0 1)).map (H ∘ G) = _
  rw [← Measure.map_map hH hGM, hGmap]
  change (Measure.pi (fun _ : I ↦ crossoverGaussianBlockLaw L)).map (fun x p ↦ F (x p)) = _
  rw [Measure.pi_map_pi (fun _ ↦ hF.aemeasurable)]
  simp only [F, map_crossoverScalarFullFilter_eq_referenceGaussian hq hδ hδ' hBulk hL]

theorem measurePreserving_crossoverFilteredAdjacentGaussian {I : Type*} [Fintype I] [DecidableEq I]
    {q δ : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1 - δ)
    {n : ℕ} (hn : 1 ≤ n) (i : Fin (n + 1)) :
    let L := n+1
    let w := crossoverScalarARWeight q L
    let A := crossoverAdjacentFrameCovariance I (crossoverScalarFilterVariance L w)
      (crossoverScalarFilterAdjacentCovariance L w)
    A.PosSemidef ∧ MeasurePreserving
      (crossoverAdjacentFrameGaussianReadout i ∘ crossoverFilteredCoordinateFamily (Finset.range L) w)
      (Measure.pi (fun _ : Fin L × I ↦ gaussianReal 0 1)) (multivariateGaussian 0 A) := by
  intro L w A
  obtain ⟨hA, hG⟩ := map_crossoverAdjacentFrameGaussianReadout I hq hδ hδ' hBulk hn i
  exact ⟨hA, (⟨(continuous_crossoverAdjacentFrameGaussianReadout i).measurable, hG⟩ :
    MeasurePreserving (crossoverAdjacentFrameGaussianReadout i) _ _).comp
    ⟨measurable_crossoverFilteredCoordinateFamily _ _,
      map_crossoverFilteredCoordinateFamily hq hδ hδ' hBulk (by omega)⟩⟩

theorem crossoverFrameAdjacentSite_eq_pow {L : ℕ} (i : Fin L) (s : Fin 2) :
    crossoverFrameAdjacentSite i s = ((finRotate L).symm ^ s.val) i := by
  fin_cases s
  · simp [crossoverFrameAdjacentSite]
  · simp [crossoverFrameAdjacentSite]

theorem crossoverFilteredCoordinateMonomialMean_pair {I : Type*} [Fintype I] [DecidableEq I]
    {q δ : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1 - δ)
    {n : ℕ} (hn : 1 ≤ n) (i : Fin (n + 1)) (a b : I × Fin 2) :
    let L := n + 1
    let w := crossoverScalarARWeight q L
    crossoverFilteredCoordinateMonomialMean (finRotate L).symm (Finset.range L) w
      ![a.2.val, b.2.val] ![a.1, b.1] i =
    crossoverAdjacentFrameCovariance I (crossoverScalarFilterVariance L w)
      (crossoverScalarFilterAdjacentCovariance L w) a b := by
  intro L w
  let A := crossoverAdjacentFrameCovariance I (crossoverScalarFilterVariance L w)
    (crossoverScalarFilterAdjacentCovariance L w)
  obtain ⟨hA, hM⟩ := measurePreserving_crossoverFilteredAdjacentGaussian (I := I) hq hδ hδ' hBulk hn i
  rw [← integral_crossoverFilteredCoordinateMonomial_eq_mean]
  have hF (x : Fin L × I → ℝ) :
      (∏ k, crossoverFilteredCoordinate (finRotate L).symm (Finset.range L) w x
        ((((finRotate L).symm) ^ (![a.2.val, b.2.val] : Fin 2 → ℕ) k) i) ((![a.1, b.1] : Fin 2 → I) k)) =
      ((crossoverAdjacentFrameGaussianReadout i ∘ crossoverFilteredCoordinateFamily (Finset.range L) w) x) a *
      ((crossoverAdjacentFrameGaussianReadout i ∘ crossoverFilteredCoordinateFamily (Finset.range L) w) x) b := by
    rw [Fin.prod_univ_two]
    change _ = crossoverFilteredCoordinate (finRotate L).symm (Finset.range L) w x (crossoverFrameAdjacentSite i a.2) a.1 *
      crossoverFilteredCoordinate (finRotate L).symm (Finset.range L) w x (crossoverFrameAdjacentSite i b.2) b.1
    rw [crossoverFrameAdjacentSite_eq_pow, crossoverFrameAdjacentSite_eq_pow]
    rfl
  simp only [hF]
  have hI : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (I × Fin 2) ↦ z a * z b)
      (multivariateGaussian 0 A) :=
    (((PiLp.continuous_apply 2 (fun _ : I × Fin 2 ↦ ℝ) a).mul
      (PiLp.continuous_apply 2 (fun _ : I × Fin 2 ↦ ℝ) b)).measurable).aestronglyMeasurable
  let F := crossoverAdjacentFrameGaussianReadout (I := I) i ∘ crossoverFilteredCoordinateFamily (Finset.range L) w
  let μ := Measure.pi (fun _ : Fin L × I ↦ gaussianReal 0 1)
  let g (z : EuclideanSpace ℝ (I × Fin 2)) := z a * z b
  have hi : (∫ z, g z ∂μ.map F) = ∫ x, g (F x) ∂μ :=
    integral_map hM.measurable.aemeasurable ((show μ.map F = multivariateGaussian 0 A from hM.map_eq).symm ▸ hI)
  rw [show μ.map F = multivariateGaussian 0 A from hM.map_eq] at hi
  change (∫ x, g (F x) ∂μ) = A a b
  rw [← hi]
  have h := covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (I × Fin 2))) hA a b
  rwa [covariance_eq_sub (memLp_multivariateGaussian_coordinate A a)
    (memLp_multivariateGaussian_coordinate A b), integral_multivariateGaussian_coordinate, zero_mul, sub_zero] at h

end NHBandPoisson
