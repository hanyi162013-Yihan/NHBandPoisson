module

public import NHBandPoisson.CriticalRingMesoscopicPathGridLaw
public import NHBandPoisson.CriticalRingWindowProfileLogMassChordVector

/-! The full mass profile and the rescaled local logarithmic path
are read from the same sampled eigenline. Its grid evaluations give
an exact joint law with the physical normalized log chord vector. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

local notation "Path" => C(unitInterval, ℝ)

def ringWindowMassMesoscopicLogPathProbability {W : ℕ} (k : ℕ) (left : Bool) (U : Set ℂ)
    (b : Fin (k+1)) : ProbabilityMeasure (Path × Path) :=
  (ringWindowLogMassProbability (W := W) k left U).map
    (fun f ↦ (ringScaledBlockMassPath (k+1) (Real.sqrt (((k+1:ℕ):ℝ)/(W:ℝ))) f,
      criticalRingMassZoomPath (quadraticRingSiteTime b) f))

theorem ringWindowMassMesoscopicLogPathProbability_map_fst {W : ℕ} (k : ℕ) (left : Bool)
    (U : Set ℂ) (b : Fin (k+1)) :
    (ringWindowMassMesoscopicLogPathProbability (W := W) k left U b).map Prod.fst =
      ringWindowScaledMassProbability (W := W) k left U := by
  rw [ringWindowScaledMassProbability_eq_map]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ringWindowMassMesoscopicLogPathProbability,ProbabilityMeasure.toMeasure_map]
  exact Measure.map_map measurable_fst
    ((continuous_ringScaledBlockMassPath (Nat.succ_pos _) _).prodMk
      (continuous_criticalRingMassZoomPath _)).measurable

theorem ringWindowMassMesoscopicLogPathProbability_map_snd {W : ℕ} (k : ℕ) (left : Bool)
    (U : Set ℂ) (b : Fin (k+1)) :
    (ringWindowMassMesoscopicLogPathProbability (W := W) k left U b).map Prod.snd =
      ringWindowMesoscopicLogPathProbability (W := W) k left U b := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ringWindowMassMesoscopicLogPathProbability,ringWindowMesoscopicLogPathProbability,
    ProbabilityMeasure.toMeasure_map]
  exact Measure.map_map measurable_snd
    ((continuous_ringScaledBlockMassPath (Nat.succ_pos _) _).prodMk
      (continuous_criticalRingMassZoomPath _)).measurable

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 9100000 in
theorem ringWindowMassMesoscopicLogPathProbability_map_grid_eval_eq_rescale
    {W : ℕ} (hW : 0 < W) (k : ℕ) (left : Bool) (U : Set ℂ)
    (b : Fin (k+1)) (hb : 0 < b.val) (j : ι → Fin (k+1))
    (hj : ∀ a, 0 < (j a).val) (hShort : ∀ a, (j a).val ≤ b.val) :
    (ringWindowMassMesoscopicLogPathProbability (W := W) k left U b).map
      (Prod.map id (ringPathEuclideanEval (fun a ↦ mesoscopicGridTime b hb (j a) (hShort a)))) =
    (ringWindowMassProfileLogMassChordVectorProbability (W := W) k left U j).map
      (Prod.map id (gaussianDiagonalMap (fun a ↦ Real.sqrt (((j a).val:ℝ)/(b.val:ℝ))))) := by
  let P := (ringWindowLogMassProbability (W := W) k left U : Measure Path)
  let A := ringScaledBlockMassPath (k+1) (Real.sqrt (((k+1:ℕ):ℝ)/(W:ℝ)))
  let T := criticalRingMassZoomPath (quadraticRingSiteTime b)
  let E := ringPathEuclideanEval (fun a ↦ mesoscopicGridTime b hb (j a) (hShort a))
  let Z := ringPathScaledLogMassChordVector k (W:ℝ) j
  let D := gaussianDiagonalMap (fun a ↦ Real.sqrt (((j a).val:ℝ)/(b.val:ℝ)))
  let G (f : Path) := (A f,T f)
  let F (f : Path) := (f,Z f)
  have hA : Measurable A := (continuous_ringScaledBlockMassPath (Nat.succ_pos _) _).measurable
  have hG : Measurable G := hA.prodMk (continuous_criticalRingMassZoomPath _).measurable
  have hF : Measurable F := measurable_id.prodMk (measurable_ringPathScaledLogMassChordVector _ _ _)
  have hE : Measurable (Prod.map id E : Path × Path → Path × EuclideanSpace ℝ ι) :=
    measurable_id.prodMap E.continuous.measurable
  have hD : Measurable (Prod.map id D : Path × EuclideanSpace ℝ ι → Path × EuclideanSpace ℝ ι) :=
    measurable_id.prodMap D.continuous.measurable
  have hRead : Prod.map id E ∘ G = Prod.map id D ∘ F ∘ A := by
    funext f
    have h₁ := congrFun (ringPathEuclideanEval_comp_mesoscopicZoom_eq_physical hW b hb j hShort) f
    have h₂ := congrFun (ringPhysicalMesoscopicLogMassVector_eq_rescale (b := b.val) (W:ℝ) j hj)
      (fun a ↦ A f (quadraticRingSiteTime a))
    change (A f,E (T f)) = (A f,D (Z (A f)))
    change E (T f) = ringPhysicalMesoscopicLogMassVector (W:ℝ) b.val 0 j
      (fun a ↦ A f (quadraticRingSiteTime a)) at h₁
    exact congrArg (fun x ↦ (A f,x)) (h₁.trans h₂)
  apply ProbabilityMeasure.toMeasure_injective
  rw [ringWindowMassProfileLogMassChordVectorProbability,ringWindowScaledMassProbability_eq_map]
  change (P.map G).map (Prod.map id E) = ((P.map A).map F).map (Prod.map id D)
  rw [Measure.map_map hE hG,hRead,Measure.map_map hF hA,Measure.map_map hD (hF.comp hA)]

end NHBandPoisson
