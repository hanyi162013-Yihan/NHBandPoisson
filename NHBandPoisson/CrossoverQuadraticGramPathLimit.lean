module

public import NHBandPoisson.CrossoverQuadraticFrameCommonLimit
public import NHBandPoisson.CrossoverTriangularWeightPath

/-! The quadratic frame limit induces a common law on positive definite
Gram paths. At each mesh point this readout is the exact finite Gram. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
local notation "Γ[" k "]" => C(unitInterval,Fin k→Fin k→ℂ)

def crossoverQuadraticGramPath (k : ℕ) (x : X[k]) : Γ[k] :=
  let f (t : unitInterval) := crossoverPositiveShearPathWeight k (x,t)
  let hf := (continuous_crossoverPositiveShearPathWeight k).comp (continuous_const.prodMk continuous_id)
  ⟨fun t ↦ f t*(f t)ᴴ,hf.matrix_mul hf.matrix_conjTranspose⟩

theorem continuous_crossoverQuadraticGramPath (k : ℕ) : Continuous (crossoverQuadraticGramPath k) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (continuous_crossoverPositiveShearPathWeight k).matrix_mul
    (continuous_crossoverPositiveShearPathWeight k).matrix_conjTranspose

theorem crossoverQuadraticGramPath_posDef (k : ℕ) (x : X[k]) (t : unitInterval) :
    Matrix.PosDef (crossoverQuadraticGramPath k x t : M[k]) := by
  let A := crossoverPositiveShearPathWeight k (x,t)
  have hA : IsUnit A := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_crossoverPositiveShearPathWeight k (x,t))
  exact Matrix.PosDef.mul_conjTranspose_self A (Matrix.vecMul_injective_of_isUnit hA)

theorem crossoverQuadraticGramPath_closedTangentState_at_grid
    (k l : ℕ) (x : GinibreHermitianComponent k→RingIncrements (l+1)) (i : Fin (l+1)) :
    (crossoverQuadraticGramPath k (crossoverClosedTangentStatePath k l x) (crossoverGridEndpoint l i.castSucc) : M[k])=
      (ginibreFrameActualTangentPrefix x i).val*((ginibreFrameActualTangentPrefix x i).val)ᴴ := by
  change crossoverPositiveShearPathWeight k (crossoverClosedTangentStatePath k l x,crossoverGridEndpoint l i.castSucc)*
    (crossoverPositiveShearPathWeight k (crossoverClosedTangentStatePath k l x,crossoverGridEndpoint l i.castSucc))ᴴ=_
  rw [crossoverPositiveShearPathWeight_closedTangentState_at_grid]

theorem crossoverQuadraticGramPath_closedTangentState_one
    (k l : ℕ) (x : GinibreHermitianComponent k→RingIncrements (l+1)) :
    crossoverQuadraticGramPath k (crossoverClosedTangentStatePath k l x) 1=(1:M[k]) := by
  let p := crossoverClosedTangentStatePath k l x
  have hLog : p.1 1=0 := crossoverClosedTangentLogPath_one k l x
  have hT : p.2 1=(1:M[k]) := by
    rw [← crossoverGridEndpoint_last_eq_one l]
    exact crossoverClosedTangentPrefixPath_at_last k l x
  have h : crossoverPositiveShearPathWeight k (p,1)=1 := by
    ext i j
    unfold crossoverPositiveShearPathWeight
    split_ifs with hij heq
    · exact (Matrix.one_apply_ne (α:=ℂ) hij.ne).symm
    · subst j
      rw [hLog]
      simp only [Pi.zero_apply,Real.exp_zero,Complex.ofReal_one,Matrix.one_apply_eq]
    · exact congrFun (congrFun hT i) j
  change crossoverPositiveShearPathWeight k (p,1)*(crossoverPositiveShearPathWeight k (p,1))ᴴ=1
  rw [h,Matrix.conjTranspose_one,mul_one]

set_option maxHeartbeats 4800000 in
theorem exists_crossoverQuadraticGramCommonLimit (k : ℕ)
    {q₀ δ τ : ℝ} (hq₀ : 0≤q₀) (hδ : 0<δ) (hqδ : q₀≤1-δ) (hτ : 0<τ) :
    ∃ A : FiniteMeasure Γ[k+1], A≠0 ∧
      ∀ (q : ℕ→ℝ), (∀ n,0≤q n) → (∀ n,q n≤1-δ) → Tendsto q atTop (𝓝 q₀) →
      ∀ (l : ℕ→ℕ),Tendsto l atTop atTop →
      ∀ (W : ℕ→ℝ),(∀ n,0<W n) → Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ) →
      ∀ hFin : ∀ n,ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n) univ<⊤,
      Tendsto (fun n ↦ (crossoverQuadraticFramePathMeasure k (l n) (q n) (W n) (hFin n)).map
        (crossoverQuadraticGramPath (k+1))) atTop (𝓝 A) := by
  obtain ⟨A,hA,H⟩ := exists_crossoverQuadraticFrameCommonLimit k hq₀ hδ hqδ hτ
  let G := crossoverQuadraticGramPath (k+1)
  have hG := continuous_crossoverQuadraticGramPath (k+1)
  have hMass : (A.map G).mass=A.mass := by
    apply ENNReal.coe_injective
    rw [FiniteMeasure.ennreal_mass,FiniteMeasure.ennreal_mass]
    change ((A:Measure X[k+1]).map G) univ=(A:Measure X[k+1]) univ
    rw [Measure.map_apply hG.measurable MeasurableSet.univ,preimage_univ]
  have hNonzero : A.map G≠0 := (FiniteMeasure.mass_nonzero_iff _).mp
    (hMass ▸ (FiniteMeasure.mass_nonzero_iff _).mpr hA)
  refine ⟨A.map G,hNonzero,?_⟩
  intro q hq hqδSeq hQL l hL W hW hRatio hFin
  exact FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (H q hq hqδSeq hQL l hL W hW hRatio hFin) hG

end NHBandPoisson
