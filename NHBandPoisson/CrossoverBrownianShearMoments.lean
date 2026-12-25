module

public import NHBandPoisson.CrossoverShearFiberLaws
public import NHBandPoisson.CrossoverRoundedShearMesh
public import NHBandPoisson.CrossoverContinuousShearMoments

/-! The uniform lattice moment bound transfers to every rounded
Brownian shear mesh with the same bound on its matrix weights. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Topology Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "U[" k "]" => Fin k×Fin 2
local notation "D[" k "," l "]" => EuclideanSpace ℝ (Fin (l+1)×U[k])
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "V[" k "]" => C(unitInterval,EuclideanSpace ℝ U[k])

set_option maxHeartbeats 4600000 in
theorem exists_crossoverBrownianShearMesh_path_fourth_le (k : ℕ) {t : ℝ} (ht : 0<t) :
    ∃ C>0,∀ {M : ℝ},0≤M → ∀ (w : unitInterval→M[k]),(∀ u,‖w u‖≤M) → ∀ m : ℕ,
      let P := crossoverBrownianShearMeshFiberLaw k m t w
      Integrable (fun y : V[k] ↦ ‖y‖^4) (P:Measure V[k]) ∧
        (∫ y : V[k],‖y‖^4 ∂(P:Measure V[k]))≤C*(M^2*(4*t/3)+1)^2 := by
  obtain ⟨C,hC,H⟩ := exists_crossoverCyclicComplexShear_path_fourth_le k (δ:=1) zero_lt_one
  refine ⟨C,hC,?_⟩
  intro M hM w hBound m P
  let τ := 4*t/3
  have hτ : 0<τ := by unfold τ; positivity
  let W (n : ℕ) := (n+1:ℝ)/τ
  have hW (n : ℕ) : 0<W n := div_pos (by positivity) hτ
  have hR (n : ℕ) : (n+1:ℝ)/W n=τ := by
    unfold W
    rw [div_div_eq_mul_div, mul_comm, mul_div_cancel_right₀ _ (by positivity : (n+1:ℝ)≠0)]
  have hRatio : Tendsto (fun n : ℕ ↦ (n+1:ℝ)/W n) atTop (𝓝 τ) := by simp only [hR,tendsto_const_nhds]
  let s (j : Fin (m+1)) := crossoverGridEndpoint m j.castSucc
  let e (j : Fin (m+1)) := crossoverGridEndpoint m j.succ
  let a (n : ℕ) (j : Fin (m+1)) := crossoverRoundShearEndpoint n (s j)
  let b (n : ℕ) (j : Fin (m+1)) := crossoverRoundShearEndpoint n (e j)
  let v (j : Fin (m+1)) := gaussianComplexMatrixRealification (w (s j))ᴴ
  have hab (n : ℕ) (j : Fin (m+1)) : (a n j).val≤(b n j).val := by
    apply crossoverRoundShearEndpoint_mono
    change (j.val:ℝ)/(m+1:ℝ)≤(j.succ.val:ℝ)/(m+1:ℝ)
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j.val) (by positivity)
  have ha : Tendsto (fun n ↦ crossoverGridEndpoint n ∘ a n) atTop (𝓝 s) :=
    tendsto_pi_nhds.mpr fun j ↦ tendsto_crossoverRoundShearEndpoint id tendsto_id (s j)
  have hb : Tendsto (fun n ↦ crossoverGridEndpoint n ∘ b n) atTop (𝓝 e) :=
    tendsto_pi_nhds.mpr fun j ↦ tendsto_crossoverRoundShearEndpoint id tendsto_id (e j)
  let B (n : ℕ) (i : Fin (n+1)) := w (s (crossoverLatticeCell m (crossoverGridEndpoint n i.castSucc)))
  have hB (n : ℕ) (i : Fin (n+1)) :
      (∑ j,if (a n j).val ≤ i.val ∧ i.val < (b n j).val then v j else 0)=
        gaussianComplexMatrixRealification (B n i)ᴴ := by
    let j := crossoverLatticeCell m (crossoverGridEndpoint n i.castSucc)
    have hMem (e₀ : Fin (m+1)) : (a n e₀).val ≤ i.val ∧ i.val < (b n e₀).val ↔ j=e₀ :=
      crossoverRoundedShearMesh_mem_iff n m i e₀
    calc
      _ = ∑ e₀ : Fin (m+1),if j=e₀ then v e₀ else 0 := by
        exact Finset.sum_congr rfl (fun e₀ _ ↦ by simp only [hMem e₀])
      _ = _ := by simp [B,j,v]
  let μ (n : ℕ) := multivariateGaussian (0:D[k,n])
    (crossoverCyclicProperComplexDriverCovariance k n 0 (W n))
  let T (n : ℕ) := crossoverGaussianBlockPrefixPath (fun i ↦ gaussianComplexMatrixRealification (B n i)ᴴ)
  let Pn (n : ℕ) := observationLaw (μ n) (T n).continuous.measurable
  have ht₀ : 3*(τ/2)/(2*(1-(0:ℝ)))=t := by unfold τ; ring
  have hWeak : Tendsto Pn atTop (𝓝 P) := by
    have h := tendsto_crossoverCyclicComplexMatrixMeshPathLaw k (fun _ ↦ 0) le_rfl zero_lt_one
      zero_lt_one (le_refl (1:ℝ)) (fun _ ↦ le_rfl) (fun _ ↦ by norm_num) tendsto_const_nhds
      id tendsto_id W hW hτ.le hRatio a b hab (fun _ ↦ v) s e v ha hb tendsto_const_nhds
    dsimp only [id] at h
    simp only [hB] at h
    rw [show P=((ProbabilityMeasure.pi (fun _ : U[k] ↦ crossoverBrownianFreeDriverLaw t)).map
      (crossoverMatrixMeshPath s e v)) from rfl,← ht₀]
    simpa only [crossoverBrownianFreeDriverLaw,Pn,μ,T] using h
  apply integrable_norm_fourth_of_weak_uniform_bound hWeak
  apply Eventually.of_forall
  intro n
  obtain ⟨hI,hM₄⟩ := H (l:=n) (q:=0) (W:=W n) (M:=M) (H:=τ)
    le_rfl (by norm_num) (hW n) hM (hR n).le (B n) (fun i ↦ hBound _)
  have hMeasure : (Pn n:Measure V[k])=(μ n).map (T n) := rfl
  have hObs : Continuous (fun y : V[k] ↦ ‖y‖^4) := continuous_norm.pow 4
  rw [hMeasure,integral_map (T n).continuous.measurable.aemeasurable hObs.measurable.aestronglyMeasurable,
    integrable_map_measure hObs.measurable.aestronglyMeasurable (T n).continuous.measurable.aemeasurable]
  exact ⟨hI,hM₄⟩

end NHBandPoisson
