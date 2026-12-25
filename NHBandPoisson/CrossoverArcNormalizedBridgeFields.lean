module

public import NHBandPoisson.CrossoverArcMassAngleWeakTests
public import NHBandPoisson.CrossoverArcEulerFieldGauge
public import NHBandPoisson.CrossoverGaussianWindingPathLimit

/-! The mass normalization of the scalar bridge is an inverse field
rescaling and therefore cancels from the arc determinant. -/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

def crossoverArcNormalizedBridgePaths (m : ℤ) (f : P×P) : P×P :=
  (unitIntervalNormalizedExponentialPath 1 f.1,f.2+crossoverWindingPath m)

theorem continuous_crossoverArcNormalizedBridgePaths (m : ℤ) :
    Continuous (crossoverArcNormalizedBridgePaths m) :=
  ((continuous_unitIntervalNormalizedExponentialPath 1).comp continuous_fst).prodMk
    (continuous_snd.add_const (crossoverWindingPath m))

theorem exists_pos_le_crossoverArcNormalizedBridgeMass (m : ℤ) (f : P×P) :
    ∃ a : ℝ, 0<a ∧ ∀ u : unitInterval, a≤(crossoverArcNormalizedBridgePaths m f).1 u := by
  let g := (crossoverArcNormalizedBridgePaths m f).1
  obtain ⟨u,_,hu⟩ := isCompact_univ.exists_isMinOn
    (Set.univ_nonempty (α:=unitInterval)) g.continuous.continuousOn
  exact ⟨g u,unitIntervalNormalizedExponentialPath_pos 1 f.1 u,fun v ↦ hu (mem_univ v)⟩

theorem crossoverArcSampledPathBorder_normalizedBridge (r s : ℂ)
    (hCouple : r*s≠0 ∨ (r=0 ∧ s=0)) (d a : ℝ) (ha : 0<a) (m : ℤ) (f : P×P)
    (hMin : ∀ u : unitInterval, a≤(crossoverArcNormalizedBridgePaths m f).1 u) (n : ℕ) :
    crossoverArcSampledPathBorder r s d
      (crossoverArcMassAngleFields a ha (crossoverArcNormalizedBridgePaths m f)) n=
      (crossoverArcBridgeMeshBorder r s d m f n).det := by
  let x := crossoverArcNormalizedBridgePaths m f
  let Z := unitIntervalPathMean (exponentialPath 1 f.1)
  let z : ℂ := (Real.log Z:ℂ)
  let c := Complex.exp (-z)
  have hZ : 0<Z := unitIntervalPathMean_exponentialPath_pos 1 f.1
  have hc : c≠0 := Complex.exp_ne_zero _
  have hLog (u : unitInterval) : Real.log (max a (x.1 u))=f.1 u-Real.log Z := by
    rw [max_eq_right (hMin u)]
    change Real.log (Z⁻¹*Real.exp (1*f.1 u))=_
    rw [Real.log_mul (inv_ne_zero hZ.ne') (Real.exp_ne_zero _),Real.log_inv,Real.log_exp,one_mul]
    ring
  have hPhase (u : unitInterval) :
      (Real.log (max a (x.1 u)):ℂ)-(x.2 u:ℂ)*Complex.I=-crossoverArcBridgePhase m f u-z := by
    rw [hLog]
    dsimp only [x,crossoverArcNormalizedBridgePaths,z,crossoverArcBridgePhase,crossoverWindingPath]
    simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.coe_mk,smul_eq_mul]
    push_cast
    ring
  have hField (u : unitInterval) :
      ((crossoverArcMassAngleFields a ha x).1 u,(crossoverArcMassAngleFields a ha x).2 u)=
        (c*Complex.exp (-crossoverArcBridgePhase m f u),
          c⁻¹*Complex.exp (crossoverArcBridgePhase m f u)) := by
    rw [crossoverArcMassAngleFields_apply,hPhase]
    dsimp only [c]
    rw [sub_eq_add_neg,Complex.exp_add,mul_comm (Complex.exp (-crossoverArcBridgePhase m f u)),
      neg_add_rev,neg_neg,neg_neg,Complex.exp_add,← Complex.exp_neg,neg_neg]
  let t (j : ℕ) := crossoverArcMeshTime n j
  let p (j : ℕ) := crossoverArcIntervalMark d (t j)*Complex.exp (-crossoverArcBridgePhaseOnLine m f (t j))
  let q (j : ℕ) := Complex.exp (crossoverArcBridgePhaseOnLine m f (t j))
  have hP (j : ℕ) : (crossoverArcSampledPathFields d (crossoverArcMassAngleFields a ha x) (t j)).1=c*p j := by
    change crossoverArcIntervalMark d (t j)*
      (crossoverArcMassAngleFields a ha x).1 (projIcc 0 1 zero_le_one (t j))=_
    rw [show (crossoverArcMassAngleFields a ha x).1 (projIcc 0 1 zero_le_one (t j))=_
      from congrArg Prod.fst (hField _)]
    unfold p crossoverArcBridgePhaseOnLine
    ring
  have hQ (j : ℕ) : (crossoverArcSampledPathFields d (crossoverArcMassAngleFields a ha x) (t j)).2=c⁻¹*q j :=
    congrArg Prod.snd (hField (projIcc 0 1 zero_le_one (t j)))
  unfold crossoverArcSampledPathBorder crossoverArcBridgeMeshBorder
  change (crossoverArcEulerCausalBorder r s ((1/(n+1):ℝ):ℂ)
    (fun j ↦ (crossoverArcSampledPathFields d (crossoverArcMassAngleFields a ha x) (t j)).1)
    (fun j ↦ (crossoverArcSampledPathFields d (crossoverArcMassAngleFields a ha x) (t j)).2) (n+1)).det=
      (crossoverArcEulerCausalBorder r s ((1/(n+1):ℝ):ℂ) p q (n+1)).det
  simp_rw [hP,hQ]
  exact det_crossoverArcEulerCausalBorder_fieldGauge r s _ c hc p q _ hCouple

theorem crossoverArcPathResponse_normalizedBridge (r s : ℂ) (hrs : r*s≠0)
    (d a : ℝ) (ha : 0<a) (m : ℤ) (f : P×P)
    (hMin : ∀ u : unitInterval, a≤(crossoverArcNormalizedBridgePaths m f).1 u) :
    crossoverArcPathResponse r s d (crossoverArcMassAngleFields a ha (crossoverArcNormalizedBridgePaths m f))=
      crossoverArcBridgeResponse r s d m f := by
  have hLeft := tendsto_crossoverArcSampledPathBorder r s hrs d id tendsto_id
    (tendsto_const_nhds (x:=crossoverArcMassAngleFields a ha (crossoverArcNormalizedBridgePaths m f)))
  have hRight := tendsto_det_crossoverArcBridgeMeshBorder r s hrs d m f
  simp only [id_eq] at hLeft
  simp_rw [crossoverArcSampledPathBorder_normalizedBridge r s (Or.inl hrs) d a ha m f hMin] at hLeft
  exact tendsto_nhds_unique hLeft hRight

end NHBandPoisson
