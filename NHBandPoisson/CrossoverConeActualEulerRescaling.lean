module

public import NHBandPoisson.CrossoverConeActualEulerCoordinates
public import NHBandPoisson.CrossoverUnrestrictedComponentSplit

/-! Splitting the orthonormal Cholesky coordinates into rows makes
the small-time scaling of the actual coordinate law exact. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory Topology

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent k
local notation "E[" k "]" => EuclideanSpace ℝ K[k]
local notation "Y[" k "]" => crossoverCholeskyEndpointSpace k

theorem crossoverCholeskyEulerCoordinates_rank_one (p : Y[0]) (d : K[1]) :
    crossoverCholeskyEulerCoordinates 0 p d = 2 * p := by
  rcases d with i | (p' | p')
  · rfl
  all_goals
    have h := p'.2.property
    rw [Subsingleton.elim p'.2.val p'.1] at h
    exact (lt_irrefl _ h).elim

theorem crossoverCholeskyEulerCoordinates_succ (k : ℕ) (p : Y[k+1])
    (d : K[k+1] ⊕ (Fin 1 ⊕ (Fin (k+1) × Fin 2))) :
    crossoverCholeskyEulerCoordinates (k+1) p ((crossoverFrameComponentSplit (k+1)).symm d) =
      match d with
      | .inl i => crossoverCholeskyEulerCoordinates k p.1 i
      | .inr (.inl _) => 2 * p.2.1
      | .inr (.inr a) => Real.sqrt 2 * p.2.2 a := by
  let e := crossoverFrameComponentSplit (k+1)
  let P := crossoverCholeskyFrameCoordinates (k+1) p
  let z := (ginibreComplexColumnRealificationEquiv (Fin (k+1))).symm p.2.2
  have hP := (hermitianLastCoordinateSplitEquiv (k+1)).apply_symm_apply
    (2 * p.2.1,(z,crossoverCholeskyFrameCoordinates k p.1))
  change hermitianLastCoordinateSplitEquiv (k+1) P =
    (2 * p.2.1,(z,crossoverCholeskyFrameCoordinates k p.1)) at hP
  rw [hermitianLastCoordinateSplitEquiv_apply] at hP
  have hz : ginibreComplexVectorRealification z = p.2.2 := by
    rw [← ginibreComplexColumnRealificationEquiv_apply]
    exact (ginibreComplexColumnRealificationEquiv _).apply_symm_apply _
  have hRe (i : Fin (k+1)) : (z i).re = p.2.2 (i,0) := by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin (k+1) × Fin 2) ↦ v (i,0)) hz
    simpa only [ginibreComplexVectorRealification,WithLp.ofLp_toLp,ite_true] using h
  have hIm (i : Fin (k+1)) : (z i).im = p.2.2 (i,1) := by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin (k+1) × Fin 2) ↦ v (i,1)) hz
    simpa only [ginibreComplexVectorRealification,WithLp.ofLp_toLp,ite_eq_right (by decide : (1 : Fin 2) ≠ 0)] using h
  change ginibreHermitianTangentComponent P (e.symm d) = _
  rcases d with (i | (j | j)) | (j | ⟨i,d⟩)
  · rw [show e.symm (.inl (.inl i)) = .inl i.castSucc from e.symm_apply_eq.mpr (by simp [e])]
    exact congrArg (fun a ↦ a.2.2.1 i) hP
  · rw [show e.symm (.inl (.inr (.inl j))) = .inr (.inl (hermitianLeadingUpperEntry j)) from
      e.symm_apply_eq.mpr (by simp [e])]
    exact congrArg (fun a ↦ Real.sqrt 2 * (a.2.2.2 j).re) hP
  · rw [show e.symm (.inl (.inr (.inr j))) = .inr (.inr (hermitianLeadingUpperEntry j)) from
      e.symm_apply_eq.mpr (by simp [e])]
    exact congrArg (fun a ↦ Real.sqrt 2 * (a.2.2.2 j).im) hP
  · have hj : j = 0 := Subsingleton.elim _ _
    subst j
    rw [show e.symm (.inr (.inl 0)) = .inl (Fin.last (k+1)) from e.symm_apply_eq.mpr (by simp [e])]
    exact congrArg Prod.fst hP
  · fin_cases d
    · change ginibreHermitianTangentComponent P (e.symm (.inr (.inr (i,0)))) = _
      rw [show e.symm (.inr (.inr (i,0))) = .inr (.inl (hermitianLastUpperEntry i)) from
        e.symm_apply_eq.mpr (by simp [e])]
      exact (congrArg (fun a ↦ Real.sqrt 2 * (a.2.1 i).re) hP).trans (by rw [hRe])
    · change ginibreHermitianTangentComponent P (e.symm (.inr (.inr (i,1)))) = _
      rw [show e.symm (.inr (.inr (i,1))) = .inr (.inr (hermitianLastUpperEntry i)) from
        e.symm_apply_eq.mpr (by simp [e])]
      exact (congrArg (fun a ↦ Real.sqrt 2 * (a.2.1 i).im) hP).trans (by rw [hIm])

theorem continuous_crossoverCholeskyEulerCoordinates (k : ℕ) :
    Continuous (crossoverCholeskyEulerCoordinates k) := by
  have hc (k : ℕ) (d : K[k+1]) : Continuous (fun p : Y[k] ↦ crossoverCholeskyEulerCoordinates k p d) := by
    induction k with
    | zero =>
      simp only [crossoverCholeskyEulerCoordinates_rank_one]
      fun_prop
    | succ k ih =>
      obtain ⟨d,rfl⟩ := (crossoverFrameComponentSplit (k+1)).symm.surjective d
      simp only [crossoverCholeskyEulerCoordinates_succ]
      rcases d with d | (_ | d)
      · exact (ih d).comp continuous_fst
      · exact continuous_const.mul continuous_snd.fst
      · exact continuous_const.mul ((EuclideanSpace.proj d).continuous.comp continuous_snd.snd)
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : K[k+1] ↦ ℝ)).symm.continuous.comp (continuous_pi (hc k))

theorem crossoverCholeskyEulerCoordinates_scale (s : ℝ) (k : ℕ) (p : Y[k]) :
    crossoverCholeskyEulerCoordinates k (crossoverCholeskyEndpointScale s k p) =
      s • crossoverCholeskyEulerCoordinates k p := by
  induction k with
  | zero =>
    ext d
    simp only [crossoverCholeskyEulerCoordinates_rank_one,PiLp.smul_apply,smul_eq_mul]
    change 2 * (s * p) = s * (2 * p)
    ring
  | succ k ih =>
    ext d
    obtain ⟨d,rfl⟩ := (crossoverFrameComponentSplit (k+1)).symm.surjective d
    simp only [PiLp.smul_apply,smul_eq_mul,crossoverCholeskyEulerCoordinates_succ]
    rcases d with d | (_ | d)
    · exact congrArg (fun u : E[k+1] ↦ u d) (ih p.1)
    · change 2 * (s * p.2.1) = s * (2 * p.2.1)
      ring
    · change Real.sqrt 2 * (s * p.2.2 d) = s * (Real.sqrt 2 * p.2.2 d)
      ring

def crossoverFreeWeylNormalizedEulerCoordinateLaw (T : ℝ) (k : ℕ) : ProbabilityMeasure E[k+1] :=
  let v (i : ℕ) := ((k : ℝ) - 2 * i) / 4
  ((crossoverFreeCholeskyTangentCoordinates v k T).map Prod.snd).map (crossoverCholeskyEulerCoordinates k)

theorem continuous_crossoverFreeWeylNormalizedEulerCoordinateLaw (k : ℕ) :
    Continuous fun T ↦ crossoverFreeWeylNormalizedEulerCoordinateLaw T k :=
  (ProbabilityMeasure.continuous_map (continuous_crossoverCholeskyEulerCoordinates k)).comp
    (continuous_crossoverFreeCholeskyNormalizedTerminalLaw _ k)

theorem crossoverFreeWeylEulerCoordinateLaw_eq_scaled (T : ℝ) (k : ℕ) :
    crossoverFreeWeylEulerCoordinateLaw T k =
      (crossoverFreeWeylNormalizedEulerCoordinateLaw T k).map (fun u ↦ Real.sqrt T • u) := by
  have hE := measurable_crossoverCholeskyEulerCoordinates k
  have hS := (continuous_crossoverCholeskyEndpointScale (Real.sqrt T) k).measurable
  have hM : Measurable (fun u : E[k+1] ↦ Real.sqrt T • u) := by
    exact (Real.sqrt T • ContinuousLinearMap.id ℝ E[k+1]).continuous.measurable
  apply ProbabilityMeasure.toMeasure_injective
  simp only [crossoverFreeWeylEulerCoordinateLaw,crossoverFreeCholeskyCoordinateLaw,
    crossoverFreeWeylNormalizedEulerCoordinateLaw,ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map hE (hS.comp measurable_snd),Measure.map_map hM hE,
    Measure.map_map (hM.comp hE) measurable_snd]
  congr 1
  funext p
  exact crossoverCholeskyEulerCoordinates_scale _ k p.2

end NHBandPoisson
