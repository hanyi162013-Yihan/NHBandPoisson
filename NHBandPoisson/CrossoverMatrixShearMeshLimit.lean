module

public import NHBandPoisson.CrossoverCyclicComplexDriverLimit
public import NHBandPoisson.CrossoverShearWeightMesh

/-! Finite matrix-weight meshes are continuous functions of the free
proper complex driver paths and therefore have the expected weak limit. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Topology BigOperators Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "V[" a "]" => EuclideanSpace ℝ a
local notation "U[" k "]" => Fin k×Fin 2
local notation "E[" k "," n "]" => EuclideanSpace ℝ (Fin (n+1)×U[k])

section MatrixMesh

variable {A B D : Type*} [Fintype A] [Fintype B] [Fintype D]

def crossoverMatrixMeshPath (a b : D→unitInterval) (w : D→Matrix A B ℝ) (f : B→P) :
    C(unitInterval,V[A]) :=
  ⟨fun t ↦ WithLp.toLp 2 fun i ↦ ∑ j : B,crossoverWeightedMeshPath a b (fun c ↦ w c i j) (f j) t,
    (PiLp.continuous_toLp 2 (fun _ : A ↦ ℝ)).comp (continuous_pi fun i ↦
      continuous_finsetSum _ fun j _ ↦ (crossoverWeightedMeshPath a b (fun c ↦ w c i j) (f j)).continuous)⟩

set_option maxHeartbeats 4400000 in
omit [Fintype A] in
theorem continuous_crossoverMatrixMeshPath :
    Continuous (fun p : ((D→unitInterval)×(D→unitInterval)×(D→Matrix A B ℝ))×(B→P) ↦
      crossoverMatrixMeshPath p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply (PiLp.continuous_toLp 2 (fun _ : A ↦ ℝ)).comp
  apply continuous_pi
  intro i
  apply continuous_finsetSum
  intro j _
  let Ω := (((D→unitInterval)×(D→unitInterval)×(D→Matrix A B ℝ))×(B→P))×unitInterval
  let H (p : Ω) := ((p.1.1.1,p.1.1.2.1,fun c ↦ p.1.1.2.2 c i j),p.1.2 j)
  have hH : Continuous H := by
    have h₀ : Continuous (fun p : Ω ↦ p.1.1.1) := continuous_fst.fst.fst
    have h₁ : Continuous (fun p : Ω ↦ p.1.1.2.1) := continuous_fst.fst.snd.fst
    have h₂ : Continuous (fun p : Ω ↦ fun c ↦ p.1.1.2.2 c i j) :=
      continuous_pi fun c ↦ by fun_prop
    have h₃ : Continuous (fun p : Ω ↦ p.1.2 j) := (continuous_apply j).comp continuous_fst.snd
    exact (h₀.prodMk (h₁.prodMk h₂)).prodMk h₃
  exact continuous_eval.comp
    ((continuous_crossoverWeightedMeshPath.comp hH).prodMk continuous_snd)

variable [DecidableEq A] [DecidableEq B]

theorem crossoverGaussianBlockPrefixPath_eq_crossoverMatrixMeshPath
    (n : ℕ) (a b : D→Fin (n+2)) (hab : ∀ j,(a j).val≤(b j).val)
    (w : D→Matrix A B ℝ) (x : EuclideanSpace ℝ (Fin (n+1)×B)) :
    crossoverGaussianBlockPrefixPath
      (fun i ↦ ∑ j,if (a j).val ≤ i.val ∧ i.val < (b j).val then w j else 0) x =
      crossoverMatrixMeshPath (crossoverGridEndpoint n ∘ a) (crossoverGridEndpoint n ∘ b) w
        (fun j ↦ quadraticOpenInterpolatedPath n 1 (euclideanCoordinateReadout (fun i ↦ (i,j)) x)) := by
  ext t i
  rw [crossoverGaussianBlockPrefixPath_apply]
  change _ = ∑ j : B,crossoverWeightedMeshPath (crossoverGridEndpoint n ∘ a) (crossoverGridEndpoint n ∘ b)
    (fun c ↦ w c i j) (quadraticOpenInterpolatedPath n 1 (euclideanCoordinateReadout (fun r ↦ (r,j)) x)) t
  apply Finset.sum_congr rfl
  intro j _
  have hWeight (r : Fin (n+1)) :
      (∑ c,if (a c).val ≤ r.val ∧ r.val < (b c).val then w c else 0) i j =
        ∑ c,if (a c).val ≤ r.val ∧ r.val < (b c).val then w c i j else 0 := by
    rw [Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro c _
    split_ifs <;> rfl
  simp_rw [hWeight]
  rw [gaussianWeightedPrefixPath_eq_crossoverWeightedMeshPath n a b hab]

end MatrixMesh

theorem tendsto_crossoverCyclicComplexMatrixMeshPathLaw (k : ℕ)
    {D : Type*} [Fintype D]
    (q : ℕ→ℝ) {q₀ δ τ : ℝ} (hq₀ : 0≤q₀) (hq₀' : q₀<1) (hδ : 0<δ) (hδ' : δ≤1)
    (hq : ∀ n,0≤q n) (hBulk : ∀ n,q n≤1-δ) (hQL : Tendsto q atTop (𝓝 q₀))
    (l : ℕ→ℕ) (hL : Tendsto l atTop atTop)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n)
    (hτ : 0≤τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (a b : (n : ℕ)→D→Fin (l n+2)) (hab : ∀ n j,(a n j).val≤(b n j).val)
    (w : ℕ→D→Matrix U[k] U[k] ℝ) (a₀ b₀ : D→unitInterval) (w₀ : D→Matrix U[k] U[k] ℝ)
    (ha : Tendsto (fun n ↦ crossoverGridEndpoint (l n) ∘ a n) atTop (𝓝 a₀))
    (hb : Tendsto (fun n ↦ crossoverGridEndpoint (l n) ∘ b n) atTop (𝓝 b₀))
    (hw : Tendsto w atTop (𝓝 w₀)) :
    let t := 3*(τ/2)/(2*(1-q₀))
    let Q := ((crossoverBrownianBridgePathLaw t).prod (crossoverGaussianEndpointLaw t)).map
      openBulkPathFromEndpoint
    let Bn (n : ℕ) (i : Fin (l n+1)) := ∑ j,if (a n j).val ≤ i.val ∧ i.val < (b n j).val
      then w n j else 0
    Tendsto (fun n ↦ observationLaw
      (multivariateGaussian (0:E[k,l n]) (crossoverCyclicProperComplexDriverCovariance k (l n) (q n) (W n)))
      (crossoverGaussianBlockPrefixPath (Bn n)).continuous.measurable) atTop
      (𝓝 ((ProbabilityMeasure.pi (fun _ : U[k] ↦ Q)).map (crossoverMatrixMeshPath a₀ b₀ w₀))) := by
  intro t Q Bn
  let g (n : ℕ) := (crossoverGridEndpoint (l n) ∘ a n,crossoverGridEndpoint (l n) ∘ b n,w n)
  let Pn (n : ℕ) := crossoverCyclicComplexDriverPathLaw k (l n) (q n) (W n)
  let P₀ := ProbabilityMeasure.pi (fun _ : U[k] ↦ Q)
  have hg : Tendsto g atTop (𝓝 (a₀,b₀,w₀)) := ha.prodMk_nhds (hb.prodMk_nhds hw)
  have hPn : Tendsto Pn atTop (𝓝 P₀) :=
    tendsto_crossoverCyclicComplexDriverPathLaw k q hq₀ hq₀' hδ hδ' hq hBulk hQL l hL W hW hτ hRatio
  let _ : FirstCountableTopology (D→Matrix U[k] U[k] ℝ) :=
    inferInstanceAs (FirstCountableTopology (D→U[k]→U[k]→ℝ))
  have h := continuous_probabilityMeasure_map_of_joint_continuous
    (continuous_crossoverMatrixMeshPath (A:=U[k]) (B:=U[k]) (D:=D))
  refine (h.continuousAt.tendsto.comp (hg.prodMk_nhds hPn)).congr (fun n ↦ ?_)
  let F := crossoverMatrixMeshPath (g n).1 (g n).2.1 (g n).2.2
  let T := crossoverCyclicComplexDriverPaths (k:=k) (n:=l n)
  let μ := multivariateGaussian (0:E[k,l n]) (crossoverCyclicProperComplexDriverCovariance k (l n) (q n) (W n))
  have hF : Measurable F := (continuous_crossoverMatrixMeshPath.comp (continuous_const.prodMk continuous_id)).measurable
  have hT : Measurable T := (continuous_crossoverCyclicComplexDriverPaths k (l n)).measurable
  apply ProbabilityMeasure.toMeasure_injective
  change ((Pn n).map F : Measure C(unitInterval,V[U[k]])) = _
  rw [ProbabilityMeasure.toMeasure_map]
  change (μ.map T).map F=μ.map _
  rw [Measure.map_map hF hT]
  congr 1
  funext x
  exact (crossoverGaussianBlockPrefixPath_eq_crossoverMatrixMeshPath (l n) (a n) (b n) (hab n) (w n) x).symm

end NHBandPoisson
