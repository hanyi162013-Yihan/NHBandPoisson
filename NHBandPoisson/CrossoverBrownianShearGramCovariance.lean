module

public import NHBandPoisson.CrossoverBrownianShearMoments
public import NHBandPoisson.CrossoverShearMomentLimit
public import NHBandPoisson.CrossoverMatrixMeshCovariance
public import NHBandPoisson.CrossoverMeshIntegral

/-! The free row endpoint covariance is the integrated Gram of the
continuous triangular weight in real coordinates. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "U[" k "]" => Fin k×Fin 2
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "R[" k "]" => Matrix U[k] U[k] ℝ
local notation "V[" k "]" => C(unitInterval,EuclideanSpace ℝ U[k])

private theorem crossoverGridEndpoint_mono (m : ℕ) :
    Monotone (crossoverGridEndpoint m) := by
  intro i j hij
  change (i.val:ℝ)/(m+1:ℝ)≤(j.val:ℝ)/(m+1:ℝ)
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (by positivity)

set_option maxHeartbeats 7800000 in
theorem crossoverBrownianShearMeshFiber_endpoint_gram (k m : ℕ) {T : ℝ} (hT : 0≤T)
    (w : unitInterval→M[k]) :
    crossoverMatrixRowEndpointCrossMoment (crossoverBrownianShearMeshFiberLaw k m T w) 1 =
      (T/(m+1:ℝ)) • ∑ j : Fin (m+1),
        gaussianComplexMatrixRealification
          ((w (crossoverGridEndpoint m j.castSucc))ᴴ*w (crossoverGridEndpoint m j.castSucc)) := by
  let a (j : Fin (m+1)) := crossoverGridEndpoint m j.castSucc
  let b (j : Fin (m+1)) := crossoverGridEndpoint m j.succ
  let A (j : Fin (m+1)) := gaussianComplexMatrixRealification (w (a j))ᴴ
  have hab (j : Fin (m+1)) : a j≤b j :=
    crossoverGridEndpoint_mono m (show j.castSucc≤j.succ by exact Nat.le_succ j.val)
  have hDisjoint : Pairwise (fun i j ↦ b i≤a j∨b j≤a i) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact Or.inl (crossoverGridEndpoint_mono m (show i.succ ≤ j.castSucc from h))
    · exact Or.inr (crossoverGridEndpoint_mono m (show j.succ ≤ i.castSucc from h))
  have h := crossoverMatrixRowEndpointCrossMoment_brownianMesh hT a b A hab hDisjoint
  change crossoverMatrixRowEndpointCrossMoment (crossoverBrownianShearMeshFiberLaw k m T w) 1=_ at h
  have hLength (j : Fin (m+1)) : (b j:ℝ)-(a j:ℝ)=1/(m+1:ℝ) := by
    change ((j.val+1:ℕ):ℝ)/(m+1:ℝ)-(j.val:ℝ)/(m+1:ℝ)=_
    rw [Nat.cast_succ,← sub_div]
    ring
  have hGram (j : Fin (m+1)) :
      A j*(A j)ᵀ=gaussianComplexMatrixRealification ((w (a j))ᴴ*w (a j)) := by
    simp only [A,← gaussianComplexMatrixRealification_conjTranspose,conjTranspose_conjTranspose,
      gaussianComplexMatrixRealification_mul]
  rw [h]
  simp_rw [hLength,hGram,← Finset.smul_sum,smul_smul]
  congr 1
  ring

def crossoverBrownianShearIntegratedGram (k : ℕ) (w : unitInterval→M[k]) : R[k] :=
  Matrix.of fun i j ↦ ∫ x : ℝ in (0:ℝ)..1,
    gaussianComplexMatrixRealification ((w (projIcc 0 1 zero_le_one x))ᴴ*
      w (projIcc 0 1 zero_le_one x)) i j

set_option maxHeartbeats 12500000 in
theorem crossoverBrownianShearFiber_endpoint_gram (k : ℕ) {T : ℝ} (hT : 0<T)
    (w : unitInterval→M[k]) (hw : Continuous w) {P₀ : ProbabilityMeasure V[k]}
    (hMesh : Tendsto (fun m ↦ crossoverBrownianShearMeshFiberLaw k m T w) atTop (𝓝 P₀)) :
    crossoverMatrixRowEndpointCrossMoment P₀ 1 = T • crossoverBrownianShearIntegratedGram k w := by
  let G (u : unitInterval) := gaussianComplexMatrixRealification ((w u)ᴴ*w u)
  have hG : Continuous G := continuous_gaussianComplexMatrixRealification.comp
    (hw.matrix_conjTranspose.matrix_mul hw)
  obtain ⟨u,_,hu⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty : (univ : Set unitInterval).Nonempty)
    (continuous_norm.comp hw).continuousOn
  obtain ⟨C,_,hFour⟩ := exists_crossoverBrownianShearMesh_path_fourth_le k hT
  have hMeshFour := hFour (norm_nonneg (w u)) w (fun s ↦ hu (mem_univ s))
  have hCov := tendsto_crossoverShearEndpointCrossMoment_of_bounded_fourth hMesh
    (Eventually.of_forall hMeshFour)
  ext i j
  have hCoord : Continuous (fun A : R[k] ↦ A i j) := by
    change Continuous (fun A : U[k]→U[k]→ℝ ↦ A i j)
    exact (continuous_apply j).comp (continuous_apply i)
  let f : C(unitInterval,ℝ) := ⟨fun u ↦ G u i j,hCoord.comp hG⟩
  have hRiemann := (tendsto_crossoverGrid_leftAverage_integral f).const_mul T
  have hEval : Continuous (fun C : C(unitInterval,R[k]) ↦ C 1 i j) :=
    hCoord.comp (continuous_eval_const (1:unitInterval))
  have hEntry := (hEval.tendsto (crossoverMatrixRowEndpointCrossMoment P₀)).comp hCov
  have hEq (m : ℕ) : crossoverMatrixRowEndpointCrossMoment (crossoverBrownianShearMeshFiberLaw k m T w) 1 i j =
      T*((∑ r : Fin (m+1),f (crossoverGridEndpoint m r.castSucc))/(m+1:ℝ)) := by
    rw [crossoverBrownianShearMeshFiber_endpoint_gram k m hT.le w]
    simp only [Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul]
    change (T/(m+1:ℝ))*(∑ r : Fin (m+1),f (crossoverGridEndpoint m r.castSucc))=_
    ring
  change Tendsto (fun m ↦ crossoverMatrixRowEndpointCrossMoment
    (crossoverBrownianShearMeshFiberLaw k m T w) 1 i j) atTop
      (𝓝 (crossoverMatrixRowEndpointCrossMoment P₀ 1 i j)) at hEntry
  simp only [hEq] at hEntry
  exact tendsto_nhds_unique hEntry hRiemann

theorem crossoverBrownianShearFiber_return_density (k : ℕ) {T : ℝ} (hT : 0<T)
    (w : unitInterval→M[k]) (hw : Continuous w) {P₀ : ProbabilityMeasure V[k]}
    (hMesh : Tendsto (fun m ↦ crossoverBrownianShearMeshFiberLaw k m T w) atTop (𝓝 P₀)) :
    crossoverGaussianReturnDensityRatio (T • (1:R[k])) (crossoverMatrixRowEndpointCrossMoment P₀ 1) =
      Real.sqrt ((crossoverBrownianShearIntegratedGram k w).det⁻¹) := by
  rw [crossoverBrownianShearFiber_endpoint_gram k hT w hw hMesh]
  unfold crossoverGaussianReturnDensityRatio
  rw [Matrix.det_smul,Matrix.det_smul,Matrix.det_one,mul_div_mul_left _ _
    (pow_ne_zero _ hT.ne'),one_div]

end NHBandPoisson
