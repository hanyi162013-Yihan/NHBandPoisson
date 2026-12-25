module

public import NHBandPoisson.CrossoverClippedMeshIntegral
public import NHBandPoisson.CrossoverBrownianShearEndpointDensity

/-! A continuum shear increment on any subinterval is Gaussian with
the Gram covariance integrated on that subinterval. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology ProbabilityTheory Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "I[" k "]" => Fin k×Fin 2
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "R[" k "]" => Matrix I[k] I[k] ℝ
local notation "V[" k "]" => C(unitInterval,EuclideanSpace ℝ I[k])

def crossoverBrownianShearIntervalGram (k : ℕ) (w : unitInterval→M[k]) (s t : unitInterval) : R[k] :=
  Matrix.of fun i j ↦ ∫ x : ℝ in (s:ℝ)..(t:ℝ),
    gaussianComplexMatrixRealification ((w (projIcc 0 1 zero_le_one x))ᴴ*
      w (projIcc 0 1 zero_le_one x)) i j

set_option maxHeartbeats 13200000 in
theorem map_crossoverBrownianShearFiber_increment (k : ℕ) {T : ℝ} (hT : 0≤T)
    (w : unitInterval→M[k]) (hw : Continuous w) {P : ProbabilityMeasure V[k]}
    (hWeak : Tendsto (fun m ↦ crossoverBrownianShearMeshFiberLaw k m T w) atTop (𝓝 P))
    {s t : unitInterval} (hst : s≤t) :
    P.map (fun f : V[k] ↦ f t-f s)=
      zeroMeanMultivariateGaussianLaw (T • crossoverBrownianShearIntervalGram k w s t) := by
  let c := crossoverUnitIntervalClip s t
  let a (m : ℕ) (j : Fin (m+1)) := crossoverGridEndpoint m j.castSucc
  let b (m : ℕ) (j : Fin (m+1)) := crossoverGridEndpoint m j.succ
  let B (m : ℕ) (j : Fin (m+1)) := gaussianComplexMatrixRealification (w (a m j))ᴴ
  let S m := T • ∑ j,((c (b m j):ℝ)-(c (a m j):ℝ)) • (B m j*(B m j)ᵀ)
  let A := T • crossoverBrownianShearIntervalGram k w s t
  have hOrder (m : ℕ) {i j : Fin (m+2)} (h : i≤j) :
      crossoverGridEndpoint m i≤crossoverGridEndpoint m j := by
    change (i.val:ℝ)/(m+1:ℝ)≤(j.val:ℝ)/(m+1:ℝ)
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)
  have hab (m : ℕ) (j : Fin (m+1)) : a m j≤b m j := hOrder m (Nat.le_succ j.val)
  have hDis (m : ℕ) : Pairwise (fun i j ↦ b m i≤a m j∨b m j≤a m i) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact Or.inl (hOrder m (show i.succ ≤ j.castSucc from h))
    · exact Or.inr (hOrder m (show j.succ ≤ i.castSucc from h))
  let F (f : V[k]) := f t-f s
  have hF : Continuous F := (continuous_eval_const t).sub (continuous_eval_const s)
  have hLaw (m : ℕ) : (crossoverBrownianShearMeshFiberLaw k m T w).map F=
      zeroMeanMultivariateGaussianLaw (S m) :=
    map_crossoverBrownianMatrixMesh_increment T hT (a m) (b m) (B m) (hab m) (hDis m) hst
  have hStar (m : ℕ) (j : Fin (m+1)) : (B m j)ᵀ=(B m j)ᴴ := by
    ext i r
    exact (star_trivial _).symm
  have hS (m : ℕ) : (S m).PosSemidef := by
    apply Matrix.PosSemidef.smul _ hT
    apply Matrix.posSemidef_sum
    intro j _
    have h : (c (a m j):ℝ)≤(c (b m j):ℝ) := monotone_crossoverUnitIntervalClip s t (hab m j)
    apply Matrix.PosSemidef.smul _ (sub_nonneg.mpr h)
    rw [hStar m j]
    exact Matrix.posSemidef_self_mul_conjTranspose _
  let G (u : unitInterval) := gaussianComplexMatrixRealification ((w u)ᴴ*w u)
  have hG : Continuous G := continuous_gaussianComplexMatrixRealification.comp
    (hw.matrix_conjTranspose.matrix_mul hw)
  have hGram (m : ℕ) (j : Fin (m+1)) : B m j*(B m j)ᵀ=G (a m j) := by
    dsimp only [B,G]
    rw [← gaussianComplexMatrixRealification_conjTranspose,conjTranspose_conjTranspose,
      ← gaussianComplexMatrixRealification_mul]
  have hEntry (i j : I[k]) : Tendsto (fun m ↦ S m i j) atTop (𝓝 (A i j)) := by
    have he : Continuous (fun H : R[k] ↦ H i j) := (continuous_apply j).comp (continuous_apply i)
    let f : C(unitInterval,ℝ) := ⟨fun u ↦ G u i j,he.comp hG⟩
    apply ((tendsto_crossoverGrid_clippedIntegral f hst).const_mul T).congr
    intro m
    unfold S
    simp only [Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,hGram]
    rfl
  have hCov : Tendsto S atTop (𝓝 A) := by
    apply tendsto_pi_nhds.mpr
    intro i
    exact tendsto_pi_nhds.mpr (hEntry i)
  have hA : A.PosSemidef := Matrix.posSemidef_is_closed.mem_of_tendsto hCov (Eventually.of_forall hS)
  have hGaussian := tendsto_zeroMeanMultivariateGaussian_of_entrywise S A hS hA hEntry
  exact tendsto_nhds_unique (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hWeak hF)
    (hGaussian.congr fun m ↦ (hLaw m).symm)

end NHBandPoisson
