module

public import NHBandPoisson.OrderedComplexGaussianProjectionRowsLaw
public import NHBandPoisson.SharedBlockProjectionRowsLimit
public import NHBandPoisson.OrderedSharedBlockEigenlineRowsLimit

/-! All the complex Haar rows can be padded to an infinite sequence.
Each fixed prefix converges to the corresponding Gaussian rows. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory TopologicalSpace
open scoped Topology Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

def padFiniteRows {Y : Type*} [Zero Y] {m : ℕ} (x : Fin m → Y) (r : ℕ) : Y :=
  if h : r < m then x ⟨r, h⟩ else 0

theorem continuous_padFiniteRows {Y : Type*} [Zero Y] [TopologicalSpace Y] (m : ℕ) :
    Continuous (padFiniteRows (Y := Y) (m := m)) := by
  apply continuous_pi
  intro r
  by_cases hr : r < m
  · simpa only [padFiniteRows, dite_eq_left hr] using (continuous_apply (⟨r, hr⟩ : Fin m))
  · simpa only [padFiniteRows, dite_eq_right hr] using (continuous_const (y := (0 : Y)))

theorem measurable_padFiniteRows {Y : Type*} [Zero Y] [MeasurableSpace Y] (m : ℕ) :
    Measurable (padFiniteRows (Y := Y) (m := m)) := by
  apply measurable_pi_iff.mpr
  intro r
  by_cases hr : r < m
  · simpa only [padFiniteRows, dite_eq_left hr] using (measurable_pi_apply (⟨r, hr⟩ : Fin m))
  · simpa only [padFiniteRows, dite_eq_right hr] using
      (measurable_const (a := (0 : Y)) : Measurable (fun _ : Fin m → Y ↦ (0 : Y)))

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {n L : ℕ}

def orderedScaledHaarSharedBlockProjectionRows
    (b : I → Fin L) (a : I → Fin (n + 2) → ℂ) (U : BlockUnitaryFamily (n + 2) L) : ℕ → I → ℂ :=
  padFiniteRows (scaledHaarSharedBlockProjectionRows b a (fun _ ↦ Function.Embedding.refl _) U)

theorem measurable_orderedScaledHaarSharedBlockProjectionRows
    {Ω : Type*} [MeasurableSpace Ω] {b : Ω → I → Fin L} (hb : Measurable b)
    {a : Ω → I → Fin (n + 2) → ℂ} (ha : Measurable a) :
    Measurable (fun p : Ω × BlockUnitaryFamily (n + 2) L ↦
      orderedScaledHaarSharedBlockProjectionRows (b p.1) (a p.1) p.2) :=
  (measurable_padFiniteRows (n + 2)).comp
    (measurable_scaledHaarSharedBlockProjectionRows hb ha (fun _ ↦ Function.Embedding.refl _))

theorem orderedScaledHaarSharedBlockProjectionRows_prefix {m : ℕ} (hm : m ≤ n + 2)
    (b : I → Fin L) (a : I → Fin (n + 2) → ℂ) (U : BlockUnitaryFamily (n + 2) L) :
    (fun r : Fin m ↦ orderedScaledHaarSharedBlockProjectionRows b a U r.val) =
      scaledHaarSharedBlockProjectionRows b a (fun _ ↦ finiteRowPrefixEmbedding hm) U := by
  funext r j
  simp only [orderedScaledHaarSharedBlockProjectionRows, padFiniteRows, dite_eq_left (r.isLt.trans_le hm)]
  rfl

set_option maxHeartbeats 12000000 in
theorem tendsto_orderedScaledHaarSharedBlockProjectionRows_with_geometry
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [PseudoMetrizableSpace X] [SecondCountableTopology X]
    (W L : ℕ → ℕ) (hW : Tendsto W atTop atTop)
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {g : ∀ n, Ω n → X} (hg : ∀ n, Measurable (g n))
    {b : ∀ n, Ω n → I → Fin (L n)} (hb : ∀ n, Measurable (b n))
    {a : ∀ n, Ω n → I → Fin (W n + 2) → ℂ} (ha : ∀ n, Measurable (a n))
    {Q : ProbabilityMeasure (X × GaussianCovarianceCone (I × Fin 2))}
    (hCov : Tendsto (fun n ↦ observationLaw (μ n) ((hg n).prodMk
      ((continuous_complexProjectionCovarianceCone (1 / 2)).measurable.comp
        (measurable_directionsSupportedOnSelectedBlocks (hb n) (ha n))))) atTop (𝓝 Q)) :
    Tendsto (fun n ↦ observationLaw ((μ n).prod (blockUnitaryHaar (W n + 2) (L n)))
      (((hg n).comp measurable_fst).prodMk (measurable_orderedScaledHaarSharedBlockProjectionRows (hb n) (ha n))))
      atTop (𝓝 (orderedComplexGaussianProjectionRowsWithGeometryLaw Q)) := by
  let H n := BlockUnitaryFamily (W n + 2) (L n)
  let ρ n := (μ n).prod (blockUnitaryHaar (W n + 2) (L n))
  let D n (p : Ω n × H n) := (g n p.1, orderedScaledHaarSharedBlockProjectionRows (b n p.1) (a n p.1) p.2)
  have hD n : Measurable (D n) := ((hg n).comp measurable_fst).prodMk
    (measurable_orderedScaledHaarSharedBlockProjectionRows (hb n) (ha n))
  let P n := observationLaw (ρ n) (hD n)
  apply tendsto_probabilityMeasure_of_orderedPrefixes P _
  intro m
  rw [map_orderedComplexGaussianProjectionRowsWithGeometryLaw_prefix]
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_atTop.mp hW) m)
  let T (j : ℕ) := j + N
  let μ' j : Measure (Ω (T j)) := μ (T j)
  let : ∀ j, IsProbabilityMeasure (μ' j) := fun j ↦ inferInstanceAs (IsProbabilityMeasure (μ (T j)))
  have hm j : m ≤ W (T j) + 2 := (hN _ (Nat.le_add_left N j)).trans (Nat.le_add_right _ _)
  let e (j : ℕ) (_ : Fin (L (T j))) := finiteRowPrefixEmbedding (hm j)
  have hT : Tendsto T atTop atTop := tendsto_add_atTop_nat N
  have h := tendsto_scaledHaarSharedBlockProjectionRows_with_geometry
    (W ∘ T) (L ∘ T) (hW.comp hT) e μ' (fun j ↦ hg (T j)) (fun j ↦ hb (T j)) (fun j ↦ ha (T j)) (hCov.comp hT)
  apply (tendsto_add_atTop_iff_nat N).mp
  refine h.congr fun j ↦ ProbabilityMeasure.toMeasure_injective ?_
  let F (p : Ω (T j) × H (T j)) : X × (Fin m → I → ℂ) :=
    (g (T j) p.1, scaledHaarSharedBlockProjectionRows (b (T j) p.1) (a (T j) p.1) (e j) p.2)
  let G : X × (ℕ → I → ℂ) → X × (Fin m → I → ℂ) := readOrderedPrefix m
  have hG : Measurable G := (continuous_readOrderedPrefix m).measurable
  have hRead : F = G ∘ D (T j) := funext fun p ↦ Prod.ext rfl
    (orderedScaledHaarSharedBlockProjectionRows_prefix (hm j) (b (T j) p.1) (a (T j) p.1) p.2).symm
  change (ρ (T j)).map F = ((ρ (T j)).map (D (T j))).map G
  rw [hRead, Measure.map_map hG (hD (T j))]

end NHBandPoisson
