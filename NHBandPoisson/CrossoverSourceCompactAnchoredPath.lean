module

public import NHBandPoisson.CrossoverSourceCompactOrbitalWeight

/-! The anchored orbital weight is a bounded continuous test on
the interpolated compact loop space. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator Topology

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "E[" k "]" => EuclideanSpace ℂ (Fin k × Fin k)
local notation "P[" k "]" => C(unitInterval,E[k])

def crossoverSourceCompactLeftTranslate {k : ℕ} (a : G[k])
    (p : C(unitInterval,M[k])) : C(unitInterval,M[k]) :=
  (⟨fun v ↦ a.val*v,continuous_const.mul continuous_id⟩ : C(M[k],M[k])).comp p

theorem continuous_crossoverSourceCompactLeftTranslate {k : ℕ} (a : G[k]) :
    Continuous (crossoverSourceCompactLeftTranslate a) :=
  ContinuousMap.continuous_postcomp _

def crossoverSourceCompactAnchoredPath {k : ℕ} (a : G[k]) (p : P[k]) : C(unitInterval,M[k]) :=
  crossoverSourceCompactLeftTranslate a (crossoverSourceCompactPathDecode p)

@[simp] theorem crossoverSourceCompactAnchoredPath_one {k : ℕ} (p : P[k]) :
    crossoverSourceCompactAnchoredPath (1:G[k]) p=crossoverSourceCompactPathDecode p := by
  ext s i j
  have h : (1:G[k]).val*(crossoverSourceCompactPathDecode p) s=(crossoverSourceCompactPathDecode p) s :=
    Matrix.one_mul _
  exact congrArg (fun A : M[k] ↦ A i j) h

theorem continuous_crossoverSourceCompactAnchoredPath {k : ℕ} (a : G[k]) :
    Continuous (crossoverSourceCompactAnchoredPath a) :=
  (continuous_crossoverSourceCompactLeftTranslate a).comp
    (⟨crossoverSourceCompactMatrixDecode k,(crossoverSourceCompactMatrixDecode k).continuous⟩ :
      C(E[k],M[k])).continuous_postcomp

theorem exists_crossoverSourceCompactAnchored_tight_invertible_paths
    (k : ℕ) (a : G[k]) {Ω : ℕ→Type*} [∀ j,MeasurableSpace (Ω j)] (ν : ∀ j,Measure (Ω j))
    [∀ j,IsProbabilityMeasure (ν j)] (g : ∀ j,Ω j→P[k]) (hg : ∀ j,Measurable (g j))
    (Q : ProbabilityMeasure P[k])
    (hWeak : Tendsto (fun j ↦ observationLaw (ν j) (hg j)) atTop (𝓝 Q))
    (hQ : ∀ᵐ f ∂(Q:Measure P[k]),∀ y,f y∈range (crossoverCompactUnitaryEmbedding (k:=k))) :
    ∀ q>0,∃ K : Set C(unitInterval,M[k]),IsCompact K ∧
      (∀ u∈K,∀ y,IsUnit (u y)) ∧
      ∀ᶠ j in atTop,(ν j).real {x | crossoverSourceCompactAnchoredPath a (g j x)∉K}≤q := by
  intro q hq
  obtain ⟨K,hK,hUnit,hMass⟩ := exists_crossoverSourceCompact_tight_invertible_paths k ν g hg Q hWeak hQ q hq
  let T := crossoverSourceCompactLeftTranslate a
  have hA : IsUnit a.val := (Matrix.isUnit_iff_isUnit_det _).mpr
    (Matrix.isUnit_det_of_right_inverse (Unitary.mul_star_self_of_mem a.property))
  refine ⟨T '' K,hK.image (continuous_crossoverSourceCompactLeftTranslate a),?_,?_⟩
  · rintro _ ⟨v,hv,rfl⟩ y
    exact hA.mul (hUnit v hv y)
  · filter_upwards [hMass] with j hj
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans hj
    intro x hx hxK
    exact hx (mem_image_of_mem T hxK)

theorem crossoverSourceCompactAnchoredPath_at_grid {k l : ℕ} (a : G[k]) (γ : Fin (l+1)→G[k])
    (i : Fin (l+1)) :
    crossoverSourceCompactAnchoredPath a (crossoverCompactBridgeInterpolatedPath l γ)
      (crossoverGridEndpoint l i.castSucc) = (a*ginibreGroupIntervalProduct γ 0 i.val).val := by
  change a.val*crossoverSourceCompactMatrixDecode k
    (crossoverCompactBridgeInterpolatedPath l γ (crossoverGridEndpoint l i.castSucc))=_
  rw [crossoverCompactBridgeInterpolatedPath_at_grid,crossoverCompactBridgeGrid,crossoverSourceCompactMatrixDecode_unitary]
  rfl

def crossoverSourceCompactAnchoredOrbitalExponent {k : ℕ} (a : G[k]) (D : M[k]) (p : P[k]) : ℂ :=
  crossoverSourcePathIntegral (crossoverSourceCompactOrbitalReadout D (crossoverSourceCompactAnchoredPath a p))

@[simp] theorem crossoverSourceCompactAnchoredOrbitalExponent_one {k : ℕ} (D : M[k]) (p : P[k]) :
    crossoverSourceCompactAnchoredOrbitalExponent 1 D p=crossoverSourceCompactOrbitalExponent D p := by
  unfold crossoverSourceCompactAnchoredOrbitalExponent crossoverSourceCompactOrbitalExponent
  rw [crossoverSourceCompactAnchoredPath_one]

theorem continuous_crossoverSourceCompactAnchoredOrbitalExponent {k : ℕ} (a : G[k]) (D : M[k]) :
    Continuous (crossoverSourceCompactAnchoredOrbitalExponent a D) :=
  continuous_crossoverSourcePathIntegral.comp
    ((continuous_crossoverSourceCompactOrbitalReadout D).comp (continuous_crossoverSourceCompactAnchoredPath a))

theorem norm_crossoverSourceCompactAnchoredOrbitalExponent_le_of_norm {k : ℕ} (a : G[k])
    (D : M[k]) (p : P[k]) (h : ∀ s,‖p s‖≤Real.sqrt (k:ℝ)) :
    ‖crossoverSourceCompactAnchoredOrbitalExponent a D p‖≤crossoverSourceCompactOrbitalCap D := by
  let u := crossoverSourceCompactAnchoredPath a p
  let B := ‖crossoverSourceCompactMatrixDecode k‖*Real.sqrt (k:ℝ)
  have hU (s : unitInterval) : ‖u s‖≤B := by
    change ‖a.val*crossoverSourceCompactMatrixDecode k (p s)‖≤B
    rw [CStarRing.norm_coe_unitary_mul]
    exact ((crossoverSourceCompactMatrixDecode k).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (h s) (norm_nonneg _))
  exact norm_crossoverSourceCompactOrbitalIntegral_le_of_norm D u hU

end NHBandPoisson
