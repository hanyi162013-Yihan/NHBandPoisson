module

public import NHBandPoisson.CrossoverSourcePositiveUniformNormalizedGram
public import NHBandPoisson.CrossoverCompactBridgeInterpolatedPath
public import NHBandPoisson.CrossoverBalancedCausalEuler
public import NHBandPoisson.CrossoverBlockEulerPathTest
public import NHBandPoisson.GinibreClosedHeightReadout
public import NHBandPoisson.GinibreSpectralBridgeGaugedMaximum

/-! Reconstruct the full positive-frame and angular tensor coefficients
from their continuous path states, with the exact physical site samples. -/

@[expose] public noncomputable section

open Matrix Filter Set
open scoped Kronecker Matrix.Norms.L2Operator Topology ComplexOrder MatrixOrder BigOperators

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "G" => ComplexUnitary F
local notation "J" => Fin (l+1)
local notation "P" => F×F
local notation "N" => P⊕P
local notation "H" => Matrix P P ℂ
local notation "d" => Fintype.card N
local notation "T" => Matrix (Fin d) (Fin d) ℂ
local notation "Γ" => C(unitInterval,Fin k→Fin k→ℂ)
local notation "State" => (C(unitInterval,Fin k→ℝ)×Γ)
local notation "Q" => EuclideanSpace ℂ P
local notation "Path" => C(unitInterval,Q)
local notation "CP" => C(unitInterval,M)
local notation "CT" => C(unitInterval,T)
abbrev CrossoverPositiveGramPath (k : ℕ) := {p : C(unitInterval,Matrix (Fin k) (Fin k) ℂ) // ∀ t,(p t).PosDef}
local notation "PP" => CrossoverPositiveGramPath k

def crossoverCompactAngularMatrix (v : Q) : M :=
  fun i j ↦ v (i,j)

theorem continuous_crossoverCompactAngularMatrix :
    Continuous (crossoverCompactAngularMatrix (k:=k)) := by
  apply continuous_matrix
  intro i j
  exact (continuous_apply (i,j)).comp (PiLp.continuous_ofLp 2 _)

theorem crossoverCompactAngularMatrix_at_grid (a : G) (x : J→G) (i : J) :
    a.val*crossoverCompactAngularMatrix
      (crossoverCompactBridgeInterpolatedPath l x (crossoverGridEndpoint l i.castSucc)) =
      (ginibreClosedHeightReadout a x i).val := by
  rw [crossoverCompactBridgeInterpolatedPath_at_grid]
  change a.val*(ginibreGroupIntervalProduct x 0 i.val).val=(ginibreClosedHeightReadout a x i).val
  rw [ginibreGroupIntervalProduct_prefix x i.isLt.le]
  rfl

def crossoverPhysicalTensorWeights (a : G) (p : CP) (u : Path) (t : unitInterval) : H×H :=
  let y := a.val*crossoverCompactAngularMatrix (u t)
  (p t ⊗ₖ yᴴ,(p t)⁻¹ ⊗ₖ y)

theorem continuous_crossoverPhysicalTensorWeights (a : G) :
    Continuous (fun x : (PP×Path)×unitInterval ↦
      crossoverPhysicalTensorWeights a x.1.1.val x.1.2 x.2) := by
  let F₀ (x : (PP×Path)×unitInterval) : M := x.1.1.val x.2
  let Y₀ (x : (PP×Path)×unitInterval) : M := a.val*crossoverCompactAngularMatrix (x.1.2 x.2)
  have hF : Continuous F₀ := (continuous_subtype_val.comp continuous_fst.fst).eval continuous_snd
  have hY : Continuous Y₀ := continuous_const.mul
    (continuous_crossoverCompactAngularMatrix.comp (continuous_fst.snd.eval continuous_snd))
  have hInv : Continuous (fun x ↦ (F₀ x)⁻¹) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hU := (Matrix.isUnit_iff_isUnit_det _).mp (x.1.1.property x.2).isUnit
    apply (continuousAt_matrix_inv (F₀ x) ?_).comp (f:=F₀) hF.continuousAt
    rw [show (Ring.inverse : ℂ → ℂ)=Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ hU.ne_zero
  apply Continuous.prodMk
  · apply continuous_matrix
    rintro ⟨i,j⟩ ⟨p,q⟩
    exact (hF.matrix_elem i p).mul (hY.matrix_conjTranspose.matrix_elem j q)
  · apply continuous_matrix
    rintro ⟨i,j⟩ ⟨p,q⟩
    exact (hInv.matrix_elem i p).mul (hY.matrix_elem j q)

def crossoverPhysicalTensorPaths (a : G) (Z : H) (c : ℂ) (p : PP) (u : Path) : CT×CT :=
  let e := (Fintype.equivFin N).symm
  let w := crossoverPhysicalTensorWeights a p.val u
  let A (t : unitInterval) : T :=
    (Matrix.fromBlocks (0:H) (-(c • (Z*(w t).2))) (-(c • (Zᴴ*(w t).1))) 0).submatrix e e
  let B (t : unitInterval) : T :=
    (Matrix.fromBlocks (w t).1 0 0 (w t).2).submatrix e e
  have hw : Continuous w := (continuous_crossoverPhysicalTensorWeights a).comp
    (continuous_const.prodMk continuous_id :
      Continuous (fun t : unitInterval ↦ ((p,u),t)))
  (⟨A,((continuous_const.matrix_fromBlocks ((continuous_const.mul hw.snd).const_smul c).neg
      ((continuous_const.mul hw.fst).const_smul c).neg continuous_const)).matrix_submatrix e e⟩,
   ⟨B,(hw.fst.matrix_fromBlocks continuous_const continuous_const hw.snd).matrix_submatrix e e⟩)

theorem continuous_crossoverPhysicalTensorPaths (a : G) (Z : H) :
    Continuous (fun x : ℂ×(PP×Path) ↦ crossoverPhysicalTensorPaths a Z x.1 x.2.1 x.2.2) := by
  let e := (Fintype.equivFin N).symm
  have hw := (continuous_crossoverPhysicalTensorWeights a).comp
    (continuous_fst.snd.prodMk continuous_snd : Continuous
      (fun x : (ℂ×(PP×Path))×unitInterval ↦ (x.1.2,x.2)))
  apply Continuous.prodMk
  · apply ContinuousMap.continuous_of_continuous_uncurry
    exact (continuous_const.matrix_fromBlocks (continuous_fst.fst.smul (continuous_const.mul hw.snd)).neg
      (continuous_fst.fst.smul (continuous_const.mul hw.fst)).neg continuous_const).matrix_submatrix e e
  · apply ContinuousMap.continuous_of_continuous_uncurry
    exact (hw.fst.matrix_fromBlocks continuous_const continuous_const hw.snd).matrix_submatrix e e

def crossoverPhysicalStateGram (l : ℕ) (x : State) : PP :=
  let p := crossoverQuadraticGramPath k x
  ⟨crossoverSourceGramCongruencePath (crossoverSourceGridGramAverage l p) p,
    crossoverSourceGramCongruencePath_posDef
      (crossoverSourceGridGramAverage_posDef l p (crossoverQuadraticGramPath_posDef k x)) p
      (crossoverQuadraticGramPath_posDef k x)⟩

def crossoverPhysicalLimitGram (x : State) : PP :=
  ⟨crossoverSourcePositiveStateGram x,crossoverSourcePositiveStateGram_posDef x⟩

theorem continuous_crossoverPhysicalLimitGram :
    Continuous (crossoverPhysicalLimitGram (k:=k)) :=
  (continuous_crossoverSourcePositiveStateGram k).subtype_mk _

set_option maxHeartbeats 2200000 in
theorem tendsto_crossoverPhysicalStateGram_varying (L : ℕ→ℕ) (hL : Tendsto L atTop atTop)
    (x : ℕ→State) (x₀ : State) (hx : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun n ↦ crossoverPhysicalStateGram (L n) (x n)) atTop
      (𝓝 (crossoverPhysicalLimitGram x₀)) := by
  apply tendsto_subtype_rng.mpr
  let p := crossoverQuadraticGramPath k
  let K := insert (p x₀) (range (p ∘ x))
  have hP := ((continuous_crossoverQuadraticGramPath k).tendsto x₀).comp hx
  have hK : IsCompact K := hP.isCompact_insert_range
  have hPos (q : Γ) (hq : q∈K) (t : unitInterval) : (Matrix.of (q t)).PosDef := by
    rcases hq with h|⟨n,rfl⟩
    · rw [h]; exact crossoverQuadraticGramPath_posDef k x₀ t
    · exact crossoverQuadraticGramPath_posDef k (x n) t
  have hNear : Tendsto (fun n ↦ dist (crossoverPhysicalStateGram (L n) (x n)).val
      (crossoverPhysicalLimitGram (x n)).val) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hL.eventually (eventually_norm_crossoverSourceGramCongruencePath_sub_le_on_compact
      K hK hPos (half_pos hε))] with n hn
    rw [dist_zero_right,Real.norm_of_nonneg dist_nonneg,dist_eq_norm]
    exact (hn (p (x n)) (mem_insert_of_mem _ (mem_range_self n))).trans_lt (half_lt_self hε)
  have hBase : Tendsto (fun n ↦ (crossoverPhysicalLimitGram (x n)).val) atTop
      (𝓝 (crossoverPhysicalLimitGram x₀).val) :=
    ((continuous_crossoverSourcePositiveStateGram k).tendsto x₀).comp hx
  apply tendsto_of_tendsto_of_dist hBase
  exact hNear.congr (fun n ↦ dist_comm _ _)

end NHBandPoisson
