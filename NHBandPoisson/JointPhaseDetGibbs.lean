module

public import NHBandPoisson.JointPhaseEdgeDegree
public import NHBandPoisson.JointPhaseVertexDegree
public import NHBandPoisson.JointPhaseGibbsMoments
public import Mathlib.MeasureTheory.Integral.Prod

/-! The polynomial prefactor and the local moment bound for the aligned
path phase law with the explicit projected Gaussian. -/

@[expose] public section

open Set MeasureTheory
open scoped Matrix NNReal ENNReal

namespace NHBandPoisson

variable {n : ℕ}

noncomputable def pathPhaseInterleavedDetWeight (W : ℕ) (σ : ℝ≥0) (u t : Fin (n+1) → ℝ) (z : ℂ)
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (g : Fin (2*n+1) → ℂ) : ℝ :=
  pathPhaseDetWeight W σ u t z (A+pathAmplitudeExpansion u t (g ∘ pathPhaseEdgeIndex))
    (g ∘ pathPhaseVertexIndex)

theorem measurable_pathPhaseInterleavedDetWeight (W : ℕ) (σ : ℝ≥0) (u t : Fin (n+1) → ℝ) (z : ℂ)
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :
    Measurable (pathPhaseInterleavedDetWeight W σ u t z A) := by
  let Y (g : Fin (2*n+1) → ℂ) := pathPhaseLiftMatrix W (A+pathAmplitudeExpansion u t (g ∘ pathPhaseEdgeIndex))
  let U (g : Fin (2*n+1) → ℂ) := pathPhaseTransverseMean W u t (g ∘ pathPhaseVertexIndex)
  let H (x : PathPhaseNoiseSample W n) := pathPhaseProjectNoise u t (pathPhaseNoiseMatrix x)
  have hY : Continuous Y := by
    apply continuous_matrix
    intro p q
    by_cases hpq : p.2=0 ∧ q.2=0
    · simp only [Y,pathPhaseLiftMatrix,Matrix.of_apply,hpq,true_and,ite_true,Matrix.add_apply,
        pathAmplitudeExpansion,Matrix.sum_apply,Matrix.smul_apply,Function.comp_apply,smul_eq_mul]
      fun_prop
    · simp only [Y,pathPhaseLiftMatrix,Matrix.of_apply,hpq,ite_false]
      exact continuous_const
  have hU : Continuous U := by
    apply continuous_matrix
    intro p q
    simp only [U,pathPhaseTransverseMean,pathPhaseVertexMean,Matrix.sum_apply,
      Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Function.comp_apply,smul_eq_mul]
    fun_prop
  have hH : Continuous H := (continuous_pathPhaseProjectNoise u t).comp continuous_pathPhaseNoiseMatrix
  let f (p : (Fin (2*n+1) → ℂ) × PathPhaseNoiseSample W n) :=
    ‖(Y p.1+(-z) • U p.1+H p.2).det‖^4
  have hf : Continuous f := by
    have hM : Continuous (fun p : (Fin (2*n+1) → ℂ) × PathPhaseNoiseSample W n ↦
        Y p.1+(-z) • U p.1+H p.2) := by
      exact ((hY.comp continuous_fst).add
        ((continuous_const (y := -z)).smul (hU.comp continuous_fst))).add (hH.comp continuous_snd)
    exact hM.matrix_det.norm.pow 4
  exact (hf.measurable.stronglyMeasurable.integral_prod_right' (ν := pathPhaseNoiseLaw W n σ)).measurable

theorem exists_pathPhaseInterleavedDetWeight_polynomial (W : ℕ) (σ : ℝ≥0) (u t : Fin (n+1) → ℝ) (z : ℂ)
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (i : Fin (2*n+1)) (g : Fin (2*n+1) → ℂ)
    (hg : g∈phaseGibbsDomain (pathPhaseVertexMask n)) :
    ∃ p : Fin 13 → ℂ, ∀ s∈Icc (0:ℝ) 1,
      vectorPolynomialEval p (s:ℂ)=(pathPhaseInterleavedDetWeight W σ u t z A (phaseScaleCoordinate i s g):ℂ) := by
  let w := g ∘ pathPhaseVertexIndex
  let y := g ∘ pathPhaseEdgeIndex
  let e := pathPhaseIndexEquiv n
  have hVert : Function.Injective (pathPhaseVertexIndex (n := n)) :=
    fun _ _ h ↦ Sum.inl.inj (e.injective h)
  have hEdge : Function.Injective (pathPhaseEdgeIndex (n := n)) :=
    fun _ _ h ↦ Sum.inr.inj (e.injective h)
  have hSep (j : Fin (n+1)) (k : Fin n) : pathPhaseVertexIndex j≠pathPhaseEdgeIndex k :=
    fun h ↦ by
      have hh : Sum.inl j=Sum.inr k := e.injective h
      cases hh
  obtain ⟨k,rfl⟩ := e.surjective i
  rcases k with k | k
  · have hk : ‖w k‖^2<1 := hg (pathPhaseVertexIndex k) (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩)
    have hwk : ‖w k‖≤1 := by nlinarith [norm_nonneg (w k)]
    obtain ⟨p,hp⟩ := exists_pathPhaseDetWeight_vertexPolynomial W σ u t z (A+pathAmplitudeExpansion u t y) w k hwk
    refine ⟨p,fun s hs ↦ ?_⟩
    rw [hp s hs]
    unfold pathPhaseInterleavedDetWeight phaseScaleCoordinate
    change _=(pathPhaseDetWeight W σ u t z
      (A+pathAmplitudeExpansion u t (Function.update g (pathPhaseVertexIndex k) _ ∘ pathPhaseEdgeIndex))
      (Function.update g (pathPhaseVertexIndex k) _ ∘ pathPhaseVertexIndex):ℂ)
    rw [Function.update_comp_eq_of_forall_ne _ _ (fun e ↦ (hSep k e).symm),
      Function.update_comp_eq_of_injective _ hVert]
    rfl
  · obtain ⟨p,hp⟩ := exists_pathPhaseDetWeight_edgePolynomial W σ u t z A y w k
    refine ⟨p,fun s hs ↦ ?_⟩
    rw [hp s hs]
    unfold pathPhaseInterleavedDetWeight phaseScaleCoordinate
    change _=(pathPhaseDetWeight W σ u t z
      (A+pathAmplitudeExpansion u t (Function.update g (pathPhaseEdgeIndex k) _ ∘ pathPhaseEdgeIndex))
      (Function.update g (pathPhaseEdgeIndex k) _ ∘ pathPhaseVertexIndex):ℂ)
    rw [Function.update_comp_eq_of_forall_ne _ _ (fun j ↦ hSep j k),
      Function.update_comp_eq_of_injective _ hEdge]
    rfl

theorem exists_pathPhaseDetGibbs_localMoment {δ C : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (hC : 0≤C) :
    ∃ τ>0, ∃ K : ℝ≥0∞, K≠⊤ ∧
      ∀ (n W : ℕ), 4/δ≤(W+2:ℝ) →
      ∀ (u t : Fin (n+1) → ℝ), (∀ i, 0<u i) → (∀ i, 0<t i) →
      ∀ z : ℂ, ‖z‖≤1 →
      (∀ e : Fin n, t e.succ/t e.castSucc≤C ∧ t e.castSucc/t e.succ≤C) →
      (∀ j, 3*‖z‖^2*t j/pathProfileWindow t j≤1-δ) →
      ∀ (σ : ℝ≥0) (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (j : Fin (2*n+1)),
        let κ := 1-2/(W+2:ℝ)
        let F := phaseGibbsWeight (pathPhaseGram u t κ z) (pathPhaseVertexMask n) κ (W+2:ℝ)
          (pathPhaseInterleavedDetWeight W σ u t z A)
        (∫⁻ g, F g*ENNReal.ofReal (Real.exp (τ*(W+2:ℝ)*‖g j‖^2)))≤K*(∫⁻ g, F g) := by
  obtain ⟨τ,hτ,K,hK,h⟩ := exists_pathPhaseGibbs_localMoment 12 hδ hδ' hC
  refine ⟨τ,hτ,K,hK,?_⟩
  intro n W hW u t hu ht z hz hRatio hReg σ A j
  exact h n (W+2:ℝ) hW u t hu ht z hz hRatio hReg (pathPhaseInterleavedDetWeight W σ u t z A)
    (fun _ ↦ pathPhaseDetWeight_nonneg _ _ _ _ _ _ _)
    (measurable_pathPhaseInterleavedDetWeight W σ u t z A)
    (exists_pathPhaseInterleavedDetWeight_polynomial W σ u t z A) j

end NHBandPoisson
