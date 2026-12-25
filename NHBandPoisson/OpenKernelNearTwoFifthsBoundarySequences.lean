module

public import NHBandPoisson.OpenKernelNearTwoFifthsBoundaryWindow
public import NHBandPoisson.OpenPathTwoFifthsHalfLineLaw
public import NHBandPoisson.WeakPathAndSequenceConvergence

/-! At sublinear length the full path converges jointly with the
boundary sequences, equipped with pointwise convergence topologies. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

def openPathBoundaryZip {J : Type*} (p : (J → ℝ) × (J → ℝ)) (j : J) : ℝ × ℝ :=
  (p.1 j, p.2 j)

theorem continuous_openPathBoundaryZip {J : Type*} :
    Continuous (openPathBoundaryZip (J := J)) :=
  continuous_pi fun j ↦ ((continuous_apply j).comp continuous_fst).prodMk
    ((continuous_apply j).comp continuous_snd)

def openPathTwoFifthsBoundarySequencesLaw (a : ℝ) : ProbabilityMeasure (ℕ → ℝ × ℝ) :=
  ((openPathTwoFifthsHalfLineLaw a).prod (openPathTwoFifthsHalfLineLaw (-a))).map openPathBoundaryZip

def openPathBoundaryWindowPairs {d : ℕ} (y : EuclideanSpace ℝ (Fin 2 × Fin d)) (j : Fin d) : ℝ × ℝ :=
  (y (0, j), y (1, j))

theorem continuous_openPathBoundaryWindowPairs {d : ℕ} : Continuous (openPathBoundaryWindowPairs (d := d)) :=
  continuous_pi fun j ↦ (EuclideanSpace.proj (0, j)).continuous.prodMk (EuclideanSpace.proj (1, j)).continuous

theorem map_openPathTwoFifthsBoundarySequencesLaw_prefix (a : ℝ) (d : ℕ) :
    (openPathTwoFifthsBoundarySequencesLaw a).map (fun x (j : Fin d) ↦ x j) =
      (multivariateGaussianProbabilityLaw (openPathTwoFifthsBoundaryWindowMean d a)
        (openPathTwoFifthsBoundaryWindowCovariance d)).map openPathBoundaryWindowPairs := by
  let P := (openPathTwoFifthsHalfLineLaw a : Measure (ℕ → ℝ))
  let Q := (openPathTwoFifthsHalfLineLaw (-a) : Measure (ℕ → ℝ))
  let J := multivariateGaussian (openPathTwoFifthsBoundaryWindowMean d a)
    (openPathTwoFifthsBoundaryWindowCovariance d)
  let R := openPathHalfLinePrefix d
  let G (y : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (j : Fin d) : ℝ × ℝ :=
    (y.1 j, y.2 j)
  let A (y : EuclideanSpace ℝ (Fin 2 × Fin d)) :=
    (openPathBoundaryWindowSide d 0 y, openPathBoundaryWindowSide d 1 y)
  have hR : Measurable R := (continuous_openPathHalfLinePrefix d).measurable
  have hG : Measurable G := (continuous_pi fun j ↦
    ((EuclideanSpace.proj j).continuous.comp continuous_fst).prodMk
      ((EuclideanSpace.proj j).continuous.comp continuous_snd)).measurable
  have hA : Measurable A :=
    ((openPathBoundaryWindowSide d 0).continuous.prodMk (openPathBoundaryWindowSide d 1).continuous).measurable
  have hLeft : P.map R =
      multivariateGaussian (openPathTwoFifthsBoundarySideMean d a) (openPathTwoFifthsBoundarySideCovariance d) :=
    congrArg ProbabilityMeasure.toMeasure (map_openPathTwoFifthsHalfLineLaw_prefix d a)
  have hRight : Q.map R =
      multivariateGaussian (openPathTwoFifthsBoundarySideMean d (-a)) (openPathTwoFifthsBoundarySideCovariance d) :=
    congrArg ProbabilityMeasure.toMeasure (map_openPathTwoFifthsHalfLineLaw_prefix d (-a))
  apply ProbabilityMeasure.toMeasure_injective
  change ((P.prod Q).map openPathBoundaryZip).map (fun x (j : Fin d) ↦ x j) = J.map openPathBoundaryWindowPairs
  have hCut : Measurable (fun (x : ℕ → ℝ × ℝ) (j : Fin d) ↦ x j) :=
    Measurable.of_eval fun j ↦ measurable_pi_apply (j : ℕ)
  rw [Measure.map_map hCut continuous_openPathBoundaryZip.measurable,
    show (fun (x : ℕ → ℝ × ℝ) (j : Fin d) ↦ x j) ∘ openPathBoundaryZip = G ∘ Prod.map R R from rfl,
    ← Measure.map_map hG (hR.prodMap hR), ← Measure.map_prod_map P Q hR hR, hLeft, hRight,
    ← show J.map A = _ from map_openPathTwoFifthsBoundaryWindowLaw_sides d a,
    Measure.map_map hG hA]
  rfl

def openPathBoundarySequences (m : ℕ) (x : Fin (m + 1) → ℝ) (j : ℕ) : ℝ × ℝ :=
  (x (openPathBoundaryWindowLeftIndex m j), x (openPathBoundaryWindowLeftIndex m j).rev)

def openPathAndBoundarySequences (m : ℕ) (x : Fin (m + 1) → ℝ) : C(unitInterval, ℝ) × (ℕ → ℝ × ℝ) :=
  ((openPathAndBoundaryWindow m 0 x).1, openPathBoundarySequences m x)

theorem continuous_openPathAndBoundarySequences (m : ℕ) : Continuous (openPathAndBoundarySequences m) :=
  (continuous_fst.comp (continuous_openPathAndBoundaryWindow m 0)).prodMk
    (continuous_pi fun j ↦ (continuous_apply (openPathBoundaryWindowLeftIndex m j)).prodMk
      (continuous_apply (openPathBoundaryWindowLeftIndex m j).rev))

theorem tendsto_openPinnedKernelPathAndBoundarySequences_nearTwoFifths_of_sublinearWidth
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop) (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    {η : ℝ} (hRadius : Tendsto (fun n ↦ Real.sqrt ((w n + 2 : ℕ) : ℝ) * (‖z n‖ ^ 2 - 2 / 5))
      atTop (𝓝 η)) :
    Tendsto (fun n ↦ (scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n)).map
      (openPathAndBoundarySequences (m n))) atTop
      (𝓝 ((poissonSwitchBrownianPathLaw.map
        (fun f ↦ Real.sqrt ((5 / 2 : ℝ) / poissonSwitchVarianceRate) • f)).prod
          (openPathTwoFifthsBoundarySequencesLaw ((5 / 12) * η)))) := by
  let B := poissonSwitchBrownianPathLaw.map
    (fun f ↦ Real.sqrt ((5 / 2 : ℝ) / poissonSwitchVarianceRate) • f)
  let a := (5 / 12) * η
  let Q := openPathTwoFifthsBoundarySequencesLaw a
  let P (n : ℕ) := scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n)
  apply tendsto_of_pathAndSequencePrefix_tendsto
  intro d
  let V := multivariateGaussianProbabilityLaw (openPathTwoFifthsBoundaryWindowMean d a)
    (openPathTwoFifthsBoundaryWindowCovariance d)
  let T := Prod.map (id : C(unitInterval, ℝ) → C(unitInterval, ℝ)) (openPathBoundaryWindowPairs (d := d))
  have hT : Continuous T := continuous_id.prodMap continuous_openPathBoundaryWindowPairs
  have hJ := tendsto_openPinnedKernelPathAndBoundaryWindow_nearTwoFifths_of_sublinearWidth
    m w hm hw z d hScale hRadius
  have h := (ProbabilityMeasure.continuous_map hT).continuousAt.tendsto.comp hJ
  change Tendsto (fun n ↦ ((P n).map (openPathAndBoundaryWindow (m n) d)).map T) atTop
    (𝓝 ((B.prod V).map T)) at h
  have hLimit : (B.prod V).map T = (B.prod Q).map (pathAndSequencePrefix d) := by
    have hC : Measurable (fun (x : ℕ → ℝ × ℝ) (j : Fin d) ↦ x j) :=
      Measurable.of_eval fun j ↦ measurable_pi_apply (j : ℕ)
    have hQ := congrArg ProbabilityMeasure.toMeasure (map_openPathTwoFifthsBoundarySequencesLaw_prefix a d)
    apply ProbabilityMeasure.toMeasure_injective
    change ((B : Measure _).prod (V : Measure _)).map T =
      ((B : Measure _).prod (Q : Measure (ℕ → ℝ × ℝ))).map (Prod.map id (fun x (j : Fin d) ↦ x j))
    rw [← Measure.map_prod_map _ _ measurable_id continuous_openPathBoundaryWindowPairs.measurable,
      ← Measure.map_prod_map _ _ measurable_id hC]
    exact congrArg ((Measure.map id (B : Measure C(unitInterval, ℝ))).prod) hQ.symm
  rw [hLimit] at h
  refine h.congr fun n ↦ ?_
  rw [probabilityMeasure_map_continuous_comp _ (continuous_openPathAndBoundaryWindow (m n) d) hT,
    probabilityMeasure_map_continuous_comp _ (continuous_openPathAndBoundarySequences (m n))
      (continuous_pathAndSequencePrefix d)]
  congr 1

end NHBandPoisson
