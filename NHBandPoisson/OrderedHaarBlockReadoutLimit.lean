module

public import NHBandPoisson.SelectedBlockCoincidenceOrderedRowsLimit

/-! Conditional Haar row laws for ordered observations that transform as
within-block coordinate shares. The directions may come from distinct
equivariant views of the same matrix. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory TopologicalSpace
open scoped Topology Matrix Matrix.Norms.L2Operator ComplexConjugate

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

def conjugateBlockDirections {Ω : Type*} {W : ℕ} (a : Ω → I → Fin W → ℂ) (x : Ω) (j : I) (i : Fin W) : ℂ :=
  conj (a x j i)

theorem measurable_conjugateBlockDirections {Ω : Type*} [MeasurableSpace Ω] {W : ℕ}
    {a : Ω → I → Fin W → ℂ} (ha : Measurable a) : Measurable (conjugateBlockDirections a) :=
  measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun i ↦
    Complex.continuous_conj.measurable.comp ((measurable_pi_apply i).comp ((measurable_pi_apply j).comp ha))

set_option maxHeartbeats 5600000 in
theorem map_orderedCoordinateReadout_prefix_eq_haar
    {d L : ℕ} {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (act : BlockUnitaryFamily (d + 2) L → Ω → Ω)
    (hAct : Measurable (fun p : Ω × BlockUnitaryFamily (d + 2) L ↦ act p.2 p.1))
    (hInv : ∀ U, μ.map (act U) = μ)
    {g : Ω → X} (hg : Measurable g) (hgInv : ∀ U x, g (act U x) = g x)
    {b : Ω → I → Fin L} (hb : Measurable b)
    {a : Ω → I → Fin (d + 2) → ℂ} (ha : Measurable a)
    {F : Ω → ℕ → I → ℝ} (hF : Measurable F)
    (hRotate : ∀ᵐ x ∂μ, ∀ (U : BlockUnitaryFamily (d + 2) L) (r : Fin (d + 2)) (j : I),
      F (act U x) r.val j = ((d + 2 : ℕ) : ℝ) * unitaryRotatedCoordinateShare (a x j) r (U (b x j)))
    {m : ℕ} (hm : m ≤ d + 2) :
    (observationLaw μ (hg.prodMk hF)).map (readOrderedPrefix m) =
      observationLaw (μ.prod (blockUnitaryHaar (d + 2) L))
        ((hg.comp measurable_fst).prodMk (continuous_squaredProjectionRows.measurable.comp
          (measurable_scaledHaarSharedBlockProjectionRows hb (measurable_conjugateBlockDirections ha)
            (fun _ ↦ finiteRowPrefixEmbedding hm)))) := by
  let H := BlockUnitaryFamily (d + 2) L
  let ν := blockUnitaryHaar (d + 2) L
  let ρ (p : Ω × H) := act p.2 p.1
  let T (x : Ω) (r : Fin m) := F x r.val
  let e := finiteRowPrefixEmbedding hm
  let R (p : Ω × H) :=
    squaredProjectionRows (scaledHaarSharedBlockProjectionRows (b p.1) (conjugateBlockDirections a p.1)
      (fun _ ↦ e) p.2)
  have hT : Measurable T := measurable_pi_iff.mpr fun r ↦ (measurable_pi_apply r.val).comp hF
  have hR : Measurable R := continuous_squaredProjectionRows.measurable.comp
    (measurable_scaledHaarSharedBlockProjectionRows hb (measurable_conjugateBlockDirections ha) (fun _ ↦ e))
  have hSame : ∀ᵐ p ∂μ.prod ν, T (ρ p) = R p := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (hT.comp hAct) hR)).2
    filter_upwards [hRotate] with x hx
    apply ae_of_all
    intro U
    ext r j
    change F (act U x) r.val j = squaredProjectionRows
      (scaledHaarProjectionRows (fun i k ↦ conj (a x i k)) e (U (b x j))) r j
    rw [squaredProjectionRows_scaledHaarProjectionRows_conj]
    exact hx U (e r) j
  have hρ : (μ.prod ν).map ρ = μ := map_prod_stateEndomorphism_of_invariant μ ν ρ hAct hInv
  let D (x : Ω) : X × (Fin m → I → ℝ) := (g x, T x)
  let G (p : Ω × H) : X × (Fin m → I → ℝ) := (g p.1, R p)
  let G₀ (p : Ω × H) : X × (Fin m → I → ℝ) := (g p.1, T (ρ p))
  have hD : Measurable D := hg.prodMk hT
  have hComp : D ∘ ρ = G₀ := funext fun p ↦ Prod.ext (hgInv p.2 p.1) rfl
  have hEq : G₀ =ᵐ[μ.prod ν] G := hSame.mono fun _ h ↦ Prod.ext rfl h
  apply ProbabilityMeasure.toMeasure_injective
  change (μ.map (fun x ↦ (g x, F x))).map (readOrderedPrefix m) = (μ.prod ν).map G
  rw [Measure.map_map (continuous_readOrderedPrefix m).measurable (hg.prodMk hF)]
  change μ.map D = (μ.prod ν).map G
  calc
    _ = ((μ.prod ν).map ρ).map D := by rw [hρ]
    _ = (μ.prod ν).map G₀ := by rw [Measure.map_map hD hAct, hComp]
    _ = _ := Measure.map_congr hEq

set_option maxHeartbeats 9600000 in
theorem tendsto_orderedCoordinateReadout_of_haar
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [PseudoMetrizableSpace X] [SecondCountableTopology X]
    (W L : ℕ → ℕ) (hW : Tendsto W atTop atTop)
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (act : ∀ n, BlockUnitaryFamily (W n + 2) (L n) → Ω n → Ω n)
    (hAct : ∀ n, Measurable (fun p : Ω n × BlockUnitaryFamily (W n + 2) (L n) ↦ act n p.2 p.1))
    (hInv : ∀ n U, (μ n).map (act n U) = μ n)
    {g : ∀ n, Ω n → X} (hg : ∀ n, Measurable (g n)) (hgInv : ∀ n U x, g n (act n U x) = g n x)
    {b : ∀ n, Ω n → I → Fin (L n)} (hb : ∀ n, Measurable (b n))
    {a : ∀ n, Ω n → I → Fin (W n + 2) → ℂ} (ha : ∀ n, Measurable (a n))
    {F : ∀ n, Ω n → ℕ → I → ℝ} (hF : ∀ n, Measurable (F n))
    (hRotate : ∀ n, ∀ᵐ x ∂μ n, ∀ U (r : Fin (W n + 2)) j,
      F n (act n U x) r.val j = ((W n + 2 : ℕ) : ℝ) * unitaryRotatedCoordinateShare (a n x j) r (U (b n x j)))
    {Q : ProbabilityMeasure (X × GaussianCovarianceCone (I × Fin 2))}
    (hCov : Tendsto (fun n ↦ observationLaw (μ n) ((hg n).prodMk
      ((continuous_complexProjectionCovarianceCone (1 / 2)).measurable.comp
        (measurable_directionsSupportedOnSelectedBlocks (hb n) (measurable_conjugateBlockDirections (ha n)))))) atTop (𝓝 Q)) :
    Tendsto (fun n ↦ observationLaw (μ n) ((hg n).prodMk (hF n))) atTop
      (𝓝 (orderedSquaredGaussianProjectionRowsWithGeometryLaw Q)) := by
  let P n := observationLaw (μ n) ((hg n).prodMk (hF n))
  apply tendsto_probabilityMeasure_of_orderedPrefixes P _
  intro m
  rw [map_orderedSquaredGaussianProjectionRowsWithGeometryLaw_prefix]
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_atTop.mp hW) m)
  let T (j : ℕ) := j + N
  let μ' j : Measure (Ω (T j)) := μ (T j)
  let : ∀ j, IsProbabilityMeasure (μ' j) := fun j ↦ inferInstanceAs (IsProbabilityMeasure (μ (T j)))
  have hm j : m ≤ W (T j) + 2 := (hN _ (Nat.le_add_left N j)).trans (Nat.le_add_right _ _)
  let e (j : ℕ) (_ : Fin (L (T j))) := finiteRowPrefixEmbedding (hm j)
  have hT : Tendsto T atTop atTop := tendsto_add_atTop_nat N
  have h := tendsto_scaledHaarSharedBlockProjectionRows_with_geometry
    (W ∘ T) (L ∘ T) (hW.comp hT) e μ' (fun j ↦ hg (T j)) (fun j ↦ hb (T j))
    (fun j ↦ measurable_conjugateBlockDirections (ha (T j))) (hCov.comp hT)
  let S (p : X × Matrix (Fin m) I ℂ) := (p.1, squaredProjectionRows p.2)
  have hS : Continuous S := continuous_fst.prodMk (continuous_squaredProjectionRows.comp continuous_snd)
  have hMap := (ProbabilityMeasure.continuous_map hS).continuousAt.tendsto.comp h
  have hLim : (gaussianComplexProjectionRowsWithGeometryLaw (R := Fin m) Q).map S =
      squaredGaussianProjectionRowsWithGeometryLaw Q := by
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.map_map hS.measurable continuous_gaussianComplexProjectionRowsReadout.measurable
  rw [hLim] at hMap
  apply (tendsto_add_atTop_iff_nat N).mp
  refine hMap.congr fun j ↦ ?_
  rw [map_orderedCoordinateReadout_prefix_eq_haar (μ (T j)) (act (T j)) (hAct (T j)) (hInv (T j))
    (hg (T j)) (hgInv (T j)) (hb (T j)) (ha (T j)) (hF (T j)) (hRotate (T j)) (hm j)]
  exact ProbabilityMeasure.toMeasure_injective (Measure.map_map hS.measurable
    (((hg (T j)).comp measurable_fst).prodMk
      (measurable_scaledHaarSharedBlockProjectionRows (hb (T j)) (measurable_conjugateBlockDirections (ha (T j))) (e j))))

end NHBandPoisson
