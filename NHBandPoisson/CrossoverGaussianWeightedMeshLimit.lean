module

public import NHBandPoisson.CrossoverShearWeightMesh
public import NHBandPoisson.CrossoverScalarGaussianShearClosure
public import NHBandPoisson.CrossoverFreeGaussianWeightedMoments

/-! Frozen lattice weights give the corresponding Brownian mesh
integral in the limit at the effective bulk time. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

def crossoverWeightedGaussianPrefixLaw (q W : ℝ) (l : ℕ) (b : Fin (l+1)→ℝ) :
    ProbabilityMeasure P :=
  let μ := quadraticRingReferenceGaussian q W (l+1)
  let _ : IsProbabilityMeasure μ := by unfold μ quadraticRingReferenceGaussian; infer_instance
  observationLaw μ (gaussianWeightedPrefixPath b).continuous.measurable

theorem crossoverWeightedGaussianPrefixLaw_eq_mesh {J : Type*} [Fintype J]
    (q W : ℝ) (l : ℕ) (a b : J→Fin (l+2)) (h : ∀ j,(a j).val ≤ (b j).val) (w : J→ℝ) :
    crossoverWeightedGaussianPrefixLaw q W l
      (fun i ↦ ∑ j,if (a j).val ≤ i.val ∧ i.val < (b j).val then w j else 0)=
      (crossoverFreeGaussianRingPathLaw q W l).map
        (crossoverWeightedMeshPath (crossoverGridEndpoint l ∘ a) (crossoverGridEndpoint l ∘ b) w) := by
  let μ := quadraticRingReferenceGaussian q W (l+1)
  let Q : P→P := crossoverWeightedMeshPath (crossoverGridEndpoint l ∘ a) (crossoverGridEndpoint l ∘ b) w
  let T := quadraticOpenInterpolatedPath l 1
  have hParam : Continuous (fun f : P ↦
      ((crossoverGridEndpoint l ∘ a,crossoverGridEndpoint l ∘ b,w),f)) :=
    continuous_const.prodMk continuous_id
  have hQ : Continuous Q := continuous_crossoverWeightedMeshPath.comp hParam
  have he : (gaussianWeightedPrefixPath
      (fun i ↦ ∑ j,if (a j).val ≤ i.val ∧ i.val < (b j).val then w j else 0) :
        EuclideanSpace ℝ (Fin (l+1))→P) = Q ∘ T :=
    funext (gaussianWeightedPrefixPath_eq_crossoverWeightedMeshPath l a b h w)
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  change μ.map _=(μ.map T).map Q
  rw [Measure.map_map hQ.measurable T.continuous.measurable,he]

set_option maxHeartbeats 5900000 in
theorem tendsto_crossoverWeightedGaussianPrefixLaw_of_mesh
    {J : Type*} [Fintype J] (q : ℕ→ℝ) {q₀ δ τ : ℝ}
    (hq₀ : 0≤q₀) (hq₀' : q₀<1) (hδ : 0<δ) (hδ' : δ≤1)
    (hq : ∀ n,0≤q n) (hBulk : ∀ n,q n≤1-δ) (hQL : Tendsto q atTop (𝓝 q₀))
    (l : ℕ→ℕ) (hL : Tendsto l atTop atTop)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n)
    (hτ : 0≤τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (a b : (n : ℕ)→J→Fin (l n+2)) (w : ℕ→J→ℝ)
    (hab : ∀ n j,(a n j).val ≤ (b n j).val)
    (a₀ b₀ : J→unitInterval) (w₀ : J→ℝ)
    (ha : Tendsto (fun n ↦ crossoverGridEndpoint (l n) ∘ a n) atTop (𝓝 a₀))
    (hb : Tendsto (fun n ↦ crossoverGridEndpoint (l n) ∘ b n) atTop (𝓝 b₀))
    (hw : Tendsto w atTop (𝓝 w₀)) :
    let t := 3*τ/(2*(1-q₀))
    let B := ((crossoverBrownianBridgePathLaw t).prod (crossoverGaussianEndpointLaw t)).map
      openBulkPathFromEndpoint
    Tendsto (fun n ↦ crossoverWeightedGaussianPrefixLaw (q n) (W n) (l n)
      (fun i ↦ ∑ j,if (a n j).val ≤ i.val ∧ i.val < (b n j).val then w n j else 0)) atTop
      (𝓝 (B.map (crossoverWeightedMeshPath a₀ b₀ w₀))) := by
  intro t B
  let g (n : ℕ) := (crossoverGridEndpoint (l n) ∘ a n,crossoverGridEndpoint (l n) ∘ b n,w n)
  let Q (n : ℕ) := crossoverFreeGaussianRingPathLaw (q n) (W n) (l n)
  have hg : Tendsto g atTop (𝓝 (a₀,b₀,w₀)) := ha.prodMk_nhds (hb.prodMk_nhds hw)
  have hQ : Tendsto Q atTop (𝓝 B) :=
    tendsto_crossoverFreeGaussianRingPathLaw q hq₀ hq₀' hδ hδ' hq hBulk hQL l hL W hW hτ hRatio
  exact (tendsto_crossoverWeightedMeshPathLaw g Q hg hQ).congr fun n ↦
    (crossoverWeightedGaussianPrefixLaw_eq_mesh (q n) (W n) (l n) (a n) (b n) (hab n) (w n)).symm


theorem isGaussian_crossoverWeightedGaussianPrefixLaw (q W : ℝ) (l : ℕ) (b : Fin (l+1)→ℝ) :
    IsGaussian (crossoverWeightedGaussianPrefixLaw q W l b:Measure P) := by
  change IsGaussian ((quadraticRingReferenceGaussian q W (l+1)).map (gaussianWeightedPrefixPath b))
  let _ : IsGaussian (quadraticRingReferenceGaussian q W (l+1)) := by
    unfold quadraticRingReferenceGaussian
    infer_instance
  infer_instance

set_option maxHeartbeats 5500000 in
theorem tendsto_crossoverScalarWeightedGaussianClosureLaw
    {δ A B : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (hA : 0<A)
    (q W : ℕ→ℝ) (l : ℕ→ℕ) (b : (n : ℕ)→Fin (l n+1)→ℝ)
    (hq : ∀ n,0≤q n) (hBulk : ∀ n,q n≤1-δ) (hW : ∀ n,0<W n)
    (hBound : ∀ᶠ n in atTop,(l n+1:ℝ)/W n≤B ∧ ∀ i,|b n i|≤A)
    (Q : ProbabilityMeasure P)
    (hWeak : Tendsto (fun n ↦ crossoverWeightedGaussianPrefixLaw (q n) (W n) (l n) (b n))
      atTop (𝓝 Q))
    (hQ : Integrable (fun f : P ↦ ‖f‖^2) (Q:Measure P))
    (hEnd : crossoverPathEndpointCrossMoment Q 1≠0) :
    let P₀ (n : ℕ) := crossoverWeightedGaussianPrefixLaw (q n) (W n) (l n) (b n)
    let R n := crossoverScalarTerminalCoefficient (crossoverPathEndpointCrossMoment (P₀ n))
    let R₀ := crossoverScalarTerminalCoefficient (crossoverPathEndpointCrossMoment Q)
    Tendsto (fun n ↦ (P₀ n).map (crossoverTerminalRegressionPath (R n))) atTop
      (𝓝 (Q.map (crossoverTerminalRegressionPath R₀))) := by
  intro P₀ R R₀
  have hP (n : ℕ) : Integrable (fun f : P ↦ ‖f‖^2) (P₀ n:Measure P) := by
    let _ := isGaussian_crossoverWeightedGaussianPrefixLaw (q n) (W n) (l n) (b n)
    exact (IsGaussian.memLp_two_id (μ:=(P₀ n:Measure P))).integrable_norm_pow (by decide : (2:ℕ)≠0)
  obtain ⟨C,hC,H⟩ := exists_crossover_freeGaussianWeightedPrefix_evenMoments hδ hδ' 2
  have hFour : ∀ᶠ n in atTop,Integrable (fun f : P ↦ ‖f‖^4) (P₀ n:Measure P) ∧
      (∫ f : P,‖f‖^4 ∂(P₀ n:Measure P))≤C*(A*Real.sqrt B)^4 := by
    filter_upwards [hBound] with n hn
    have h := H (hq n) (hBulk n) (hW n) (l n) (b n) hA hn.2
    let ν := quadraticRingReferenceGaussian (q n) (W n) (l n+1)
    let T := gaussianWeightedPrefixPath (b n)
    have hF : Continuous (fun f : P ↦ ‖f‖^4) := continuous_norm.pow 4
    have hT := T.continuous.measurable
    change Integrable _ (ν.map T) ∧ (∫ f : P,‖f‖^4 ∂ν.map T)≤_
    refine ⟨(integrable_map_measure hF.aestronglyMeasurable hT.aemeasurable).mpr h.1,?_⟩
    rw [integral_map hT.aemeasurable hF.aestronglyMeasurable]
    refine h.2.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    exact pow_le_pow_left₀ (mul_nonneg hA.le (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hn.1) hA.le) 4
  exact tendsto_crossoverScalarTerminalProjectedLaw_of_fourth_bound hWeak hQ
    (Eventually.of_forall hP) hFour hEnd

end NHBandPoisson
