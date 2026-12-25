module

public import NHBandPoisson.ComplexCholesky
public import NHBandPoisson.CrossoverCholeskyEndpointWeakContinuity
public import NHBandPoisson.CrossoverConeEndpointDistribution

/-! The sequential coordinates recover the cone endpoint uniquely.
They therefore define a measurable chart on their image. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ComplexOrder Matrix.Norms.Elementwise ProbabilityTheory

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
local notation "S[" k "]" => (Fin k→ℝ)×M[k]
local notation "Y[" k "]" => crossoverCholeskyEndpointSpace k

instance (k : ℕ) : PolishSpace Y[k] := by
  induction k with
  | zero => exact inferInstanceAs (PolishSpace ℝ)
  | succ k ih =>
    let := ih
    exact inferInstanceAs (PolishSpace (Y[k]×(ℝ×EuclideanSpace ℝ (Fin (k+1)×Fin 2))))

theorem continuous_crossoverCholeskyStateFromEndpoints (k : ℕ) :
    Continuous (crossoverCholeskyStateFromEndpoints k) := by
  induction k with
  | zero =>
    change Continuous (fun y : ℝ ↦ ((fun _ : Fin 1 ↦ y),fun _ _ : Fin 1 ↦ (Real.exp y:ℂ)))
    exact (continuous_pi fun _ ↦ continuous_id).prodMk
      (continuous_pi fun _ ↦ continuous_pi fun _ ↦ Complex.continuous_ofReal.comp Real.continuous_exp)
  | succ k ih =>
    exact (continuous_crossoverCholeskyTerminalStateExtend (k+1)).comp
      ((ih.comp continuous_fst).prodMk continuous_snd)

theorem crossoverCholeskyStateFromEndpoints_lower_and_diag (k : ℕ) (p : Y[k]) :
    (crossoverCholeskyStateFromEndpoints k p).2.IsLowerTriangular ∧
      ∀ i,(crossoverCholeskyStateFromEndpoints k p).2 i i=
        (Real.exp ((crossoverCholeskyStateFromEndpoints k p).1 i):ℂ) := by
  induction k with
  | zero =>
    refine ⟨fun i j h ↦ ?_,fun _ ↦ rfl⟩
    have hi := i.isLt
    have hj := j.isLt
    change i.val<j.val at h
    change i.val<1 at hi
    change j.val<1 at hj
    omega
  | succ k ih =>
    obtain ⟨hL,hD⟩ := ih p.1
    let j := k+1
    change (crossoverCholeskyTerminalStateExtend j (crossoverCholeskyStateFromEndpoints k p.1) p.2.1 p.2.2).2.IsLowerTriangular ∧ _
    constructor
    · intro a b h
      induction a using Fin.lastCases with
      | last => exact (not_lt_of_ge (Fin.le_last _) h).elim
      | cast a =>
        induction b using Fin.lastCases with
        | last =>
          simp [crossoverCholeskyTerminalStateExtend,crossoverTriangularRowMatrix,Matrix.submatrix_apply,
            finSumFinEquiv_symm_apply_castSucc,finSumFinEquiv_symm_last]
        | cast b =>
          simpa [crossoverCholeskyTerminalStateExtend,crossoverTriangularRowMatrix,Matrix.submatrix_apply,
            finSumFinEquiv_symm_apply_castSucc] using hL (show a<b from h)
    · intro a
      induction a using Fin.lastCases with
      | last =>
        simp [crossoverCholeskyStateFromEndpoints,crossoverCholeskyTerminalStateExtend,
          crossoverTriangularRowMatrix,Matrix.submatrix_apply,finSumFinEquiv_symm_last]
      | cast a =>
        simpa [crossoverCholeskyStateFromEndpoints,crossoverCholeskyTerminalStateExtend,
          crossoverTriangularRowMatrix,Matrix.submatrix_apply,finSumFinEquiv_symm_apply_castSucc] using hD a

private theorem injective_crossoverConjugateShearReadout (k : ℕ) :
    Function.Injective (crossoverConjugateShearReadout (k:=k)) := by
  intro x y h
  apply PiLp.ext
  intro ij
  rcases ij with ⟨i,j⟩
  have he := congrFun h i
  have hr : x (i,0)=y (i,0) := congrArg Complex.re he
  have hi : x (i,1)=y (i,1) := neg_injective (congrArg Complex.im he)
  fin_cases j
  · exact hr
  · exact hi

theorem injective_crossoverCholeskyStateFromEndpoints_matrix (k : ℕ) :
    Function.Injective (fun p : Y[k] ↦ (crossoverCholeskyStateFromEndpoints k p).2) := by
  induction k with
  | zero =>
    intro p q h
    apply Real.exp_injective
    exact congrArg (fun A : M[1] ↦ (A 0 0).re) h
  | succ k ih =>
    intro p q h
    let j := k+1
    let A := (crossoverCholeskyStateFromEndpoints k p.1).2
    let B := (crossoverCholeskyStateFromEndpoints k q.1).2
    let u := crossoverConjugateShearReadout p.2.2
    let v := crossoverConjugateShearReadout q.2.2
    change (crossoverCholeskyTerminalStateExtend j (crossoverCholeskyStateFromEndpoints k p.1) p.2.1 p.2.2).2 =
      (crossoverCholeskyTerminalStateExtend j (crossoverCholeskyStateFromEndpoints k q.1) q.2.1 q.2.2).2 at h
    have hAB : A=B := by
      ext a b
      have h' := congrArg (fun M : M[j+1] ↦ M a.castSucc b.castSucc) h
      simpa [A,B,crossoverCholeskyTerminalStateExtend,crossoverTriangularRowMatrix,Matrix.submatrix_apply,
        finSumFinEquiv_symm_apply_castSucc] using h'
    have hy : p.2.1=q.2.1 := by
      apply Real.exp_injective
      have h' := congrArg (fun M : M[j+1] ↦ (M (Fin.last j) (Fin.last j)).re) h
      simp only [crossoverCholeskyTerminalStateExtend,crossoverTriangularRowMatrix,Matrix.submatrix_apply,
        finSumFinEquiv_symm_last,Matrix.fromBlocks_apply₂₂,Matrix.smul_apply,Matrix.one_apply_eq,
        smul_eq_mul,mul_one,Complex.ofReal_re] at h'
      exact h'
    have hz : u ᵥ* A=v ᵥ* B := by
      funext b
      have h' := congrArg (fun M : M[j+1] ↦ M (Fin.last j) b.castSucc) h
      simpa [u,v,A,B,crossoverCholeskyTerminalStateExtend,crossoverTriangularRowMatrix,Matrix.submatrix_apply,
        finSumFinEquiv_symm_apply_castSucc,finSumFinEquiv_symm_last] using h'
    obtain ⟨hL,hD⟩ := crossoverCholeskyStateFromEndpoints_lower_and_diag k p.1
    have hDet : IsUnit A.det := by
      apply isUnit_iff_ne_zero.mpr
      rw [Matrix.det_of_isLowerTriangular _ hL]
      refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
      change (crossoverCholeskyStateFromEndpoints k p.1).2 i i≠0
      rw [hD]
      exact Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
    rw [← hAB] at hz
    have huv := congrArg (fun w : Fin j→ℂ ↦ w ᵥ* A⁻¹) hz
    simp only [Matrix.vecMul_vecMul,Matrix.mul_nonsing_inv A hDet,Matrix.vecMul_one] at huv
    exact Prod.ext (ih hAB) (Prod.ext hy (injective_crossoverConjugateShearReadout j huv))

theorem crossoverConeFromCholeskyStateFromEndpoints_eq_gram (k : ℕ) (p : Y[k]) :
    let A := (crossoverCholeskyStateFromEndpoints k p).2
    crossoverConeFromCholeskyTerminalState (k+1) (crossoverCholeskyStateFromEndpoints k p)=A*Aᴴ := by
  let s := crossoverCholeskyStateFromEndpoints k p
  obtain ⟨hL,hD⟩ := crossoverCholeskyStateFromEndpoints_lower_and_diag k p
  let x : C(unitInterval,Fin (k+1)→ℝ)×C(unitInterval,M[k+1]) :=
    (ContinuousMap.const unitInterval s.1,ContinuousMap.const unitInterval s.2)
  have hA : crossoverPositiveShearPathWeight (k+1) (x,1)=s.2 := by
    ext i j
    unfold crossoverPositiveShearPathWeight
    split_ifs with hlt heq
    · exact (hL hlt).symm
    · subst j
      exact (hD i).symm
    · rfl
  change crossoverPositiveShearPathWeight (k+1) (x,1)*
    (crossoverPositiveShearPathWeight (k+1) (x,1))ᴴ = s.2*s.2ᴴ
  rw [hA]

theorem injective_crossoverConeFromCholeskyEndpoints (k : ℕ) :
    Function.Injective (crossoverConeFromCholeskyTerminalState (k+1) ∘ crossoverCholeskyStateFromEndpoints k) := by
  intro p q h
  change crossoverConeFromCholeskyTerminalState (k+1) (crossoverCholeskyStateFromEndpoints k p)=
    crossoverConeFromCholeskyTerminalState (k+1) (crossoverCholeskyStateFromEndpoints k q) at h
  rw [crossoverConeFromCholeskyStateFromEndpoints_eq_gram,crossoverConeFromCholeskyStateFromEndpoints_eq_gram] at h
  let A := (crossoverCholeskyStateFromEndpoints k p).2
  let B := (crossoverCholeskyStateFromEndpoints k q).2
  have hFactor (y : Y[k]) :
      let C := (crossoverCholeskyStateFromEndpoints k y).2
      IsComplexCholeskyFactor (C*Cᴴ) Cᴴ := by
    dsimp
    obtain ⟨hL,hD⟩ := crossoverCholeskyStateFromEndpoints_lower_and_diag k y
    refine ⟨fun i j hij ↦ ?_,fun i ↦ ?_,by rw [Matrix.conjTranspose_conjTranspose]⟩
    · exact star_eq_zero.mpr (hL hij)
    · rw [Matrix.conjTranspose_apply,hD,Complex.star_def,Complex.conj_ofReal]
      exact Complex.pos_iff.mpr ⟨Real.exp_pos _,rfl⟩
  have hA : IsComplexCholeskyFactor (A*Aᴴ) Aᴴ := hFactor p
  have hB : IsComplexCholeskyFactor (A*Aᴴ) Bᴴ := h.symm ▸ hFactor q
  have heq := congrArg Matrix.conjTranspose (hA.unique hB)
  simpa only [Matrix.conjTranspose_conjTranspose] using
    injective_crossoverCholeskyStateFromEndpoints_matrix k (show A=B by simpa using heq)

theorem measurableEmbedding_crossoverConeFromCholeskyEndpoints (k : ℕ) :
    MeasurableEmbedding (crossoverConeFromCholeskyTerminalState (k+1) ∘ crossoverCholeskyStateFromEndpoints k) :=
  ((continuous_crossoverConeFromCholeskyTerminalState (k+1)).comp
    (continuous_crossoverCholeskyStateFromEndpoints k)).measurableEmbedding
      (injective_crossoverConeFromCholeskyEndpoints k)

theorem restrict_crossoverFreeCholeskyState_coneEndpoint {T : ℝ} (hT : 0<T) (v : ℕ→ℝ) (k : ℕ)
    {s : Set Y[k]} (hs : MeasurableSet s) :
    let H := crossoverConeFromCholeskyTerminalState (k+1) ∘ crossoverCholeskyStateFromEndpoints k
    let F := crossoverConeFromCholeskyTerminalState (k+1) ∘ crossoverCholeskyTerminalState (k+1)
    (crossoverFreeCholeskyState hT v k:Measure X[k+1]).restrict
        (F ⁻¹' (H '' s)) =
      ((crossoverCholeskyEndpointVolume k).restrict s).bind (crossoverCholeskyEndpointDensityKernel hT v k) := by
  intro H F
  let K := crossoverCholeskyEndpointDensityKernel hT v k
  let A := crossoverCholeskyEndpointVolume k
  have hH : MeasurableEmbedding H := measurableEmbedding_crossoverConeFromCholeskyEndpoints k
  have hF : Measurable F := ((continuous_crossoverConeFromCholeskyTerminalState _).comp
    (continuous_crossoverCholeskyTerminalState _)).measurable
  have hS : MeasurableSet (F ⁻¹' (H '' s)) := hF (hH.measurableSet_image.mpr hs)
  rw [← crossoverCholeskyEndpointDensityKernel_integrates hT v k]
  ext t ht
  change (A.bind K).restrict (F ⁻¹' (H '' s)) t=(A.restrict s).bind K t
  rw [Measure.restrict_apply ht,Measure.bind_apply (ht.inter hS) K.measurable.aemeasurable,
    Measure.bind_apply ht K.measurable.aemeasurable,← lintegral_indicator hs]
  apply lintegral_congr
  intro p
  have hEnd : ∀ᵐ x ∂K p,F x=H p :=
    (ae_crossoverCholeskyEndpointDensityKernel_terminal hT v k p).mono fun _ h ↦
      congrArg (crossoverConeFromCholeskyTerminalState (k+1)) h
  have hImage : H p∈H '' s ↔ p∈s := hH.injective.mem_set_image
  by_cases hp : p∈s
  · rw [Set.indicator_of_mem hp]
    apply measure_congr
    exact hEnd.mono fun x hx ↦ by simp [hx,hImage.mpr hp]
  · rw [Set.indicator_of_notMem hp,← measure_empty (μ:=K p)]
    apply measure_congr
    exact hEnd.mono fun x hx ↦ by simp [hx,show H p∉H '' s from fun h ↦ hp (hImage.mp h)]

end NHBandPoisson
