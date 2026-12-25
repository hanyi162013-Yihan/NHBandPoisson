module

public import NHBandPoisson.SelectedSharedBlockMultiRowLimit
public import NHBandPoisson.OrderedGaussianProjectionRowsLaw

/-! Every finite row prefix is eventually present in a growing block.
Prefix limits give joint convergence for the full row sequence in product topology. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Matrix Matrix.Norms.L2Operator Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {n L : ℕ}

local notation "A" => BandMatrix (n + 2) L
local notation "Index" => Fin (Fintype.card (Site (n + 2) L))

def orderedSelectedScaledSharedBlockEigenlineRows (left : I → Bool) (s : I → A → Index)
    (b : I → A → Fin L) (x : A) (r : ℕ) : I → ℝ :=
  if hr : r < n + 2 then selectedScaledSharedBlockEigenlineShares left s b (fun _ ↦ ⟨r, hr⟩) x
  else 0

theorem measurable_orderedSelectedScaledSharedBlockEigenlineRows
    (left : I → Bool) {s : I → A → Index} (hs : ∀ j, Measurable (s j))
    {b : I → A → Fin L} (hb : ∀ j, Measurable (b j)) :
    Measurable (orderedSelectedScaledSharedBlockEigenlineRows left s b) := by
  apply measurable_pi_iff.mpr
  intro r
  by_cases hr : r < n + 2
  · simpa only [orderedSelectedScaledSharedBlockEigenlineRows, dite_eq_left hr] using
      measurable_selectedScaledSharedBlockEigenlineShares left hs hb (fun _ ↦ ⟨r, hr⟩)
  · simpa only [orderedSelectedScaledSharedBlockEigenlineRows, dite_eq_right hr] using
      (measurable_const (a := (0 : I → ℝ)) : Measurable (fun _ : A ↦ (0 : I → ℝ)))

def finiteRowPrefixEmbedding {m d : ℕ} (h : m ≤ d) : Fin m ↪ Fin d :=
  ⟨Fin.castLE h, fun _ _ hEq ↦ Fin.ext (congrArg (fun r : Fin d ↦ r.val) hEq)⟩

theorem orderedSelectedScaledSharedBlockEigenlineRows_prefix
    {m : ℕ} (h : m ≤ n + 2)
    (left : I → Bool) (s : I → A → Index) (b : I → A → Fin L) (x : A) :
    (fun r : Fin m ↦ orderedSelectedScaledSharedBlockEigenlineRows left s b x r.val) =
      selectedScaledSharedBlockMultiRowShares left s b (fun _ ↦ finiteRowPrefixEmbedding h) x := by
  funext r
  have hr : r.val < n + 2 := r.isLt.trans_le h
  simp only [orderedSelectedScaledSharedBlockEigenlineRows, dite_eq_left hr]
  rfl

set_option maxHeartbeats 8100000 in
theorem tendsto_orderedSelectedScaledSharedBlockEigenlineRows_with_geometry
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [PseudoMetrizableSpace X] [SecondCountableTopology X]
    (W L : ℕ → ℕ) (hW : Tendsto W atTop atTop)
    (μ : ∀ n, Measure (BandMatrix (W n + 2) (L n))) [∀ n, IsProbabilityMeasure (μ n)]
    (hInv : ∀ n (U : BlockUnitaryFamily (W n + 2) (L n)), (μ n).map (unitaryBlockConjugation U) = μ n)
    (hSupport : ∀ n, ∀ᵐ x ∂μ n, HasPositiveOrientedBlockRepresentatives x)
    (left : I → Bool) {s : ∀ n, I → BandMatrix (W n + 2) (L n) → Fin (Fintype.card (Site (W n + 2) (L n)))}
    (hs : ∀ n j, Measurable (s n j))
    (hsInv : ∀ n j U x, s n j (unitaryBlockConjugation U x) = s n j x)
    {g : ∀ n, BandMatrix (W n + 2) (L n) → X} (hg : ∀ n, Measurable (g n))
    (hgInv : ∀ n U x, g n (unitaryBlockConjugation U x) = g n x)
    {b : ∀ n, I → BandMatrix (W n + 2) (L n) → Fin (L n)} (hb : ∀ n j, Measurable (b n j))
    (hbInv : ∀ n j U x, b n j (unitaryBlockConjugation U x) = b n j x)
    {Q : ProbabilityMeasure (X × GaussianCovarianceCone (I × Fin 2))}
    (hCov : Tendsto (fun n ↦ observationLaw (μ n) ((hg n).prodMk
      ((continuous_complexProjectionCovarianceCone (1 / 2)).measurable.comp
        (measurable_directionsSupportedOnSelectedBlocks (measurable_pi_iff.mpr (hb n))
          (measurable_conjSelectedNormalizedSharedBlockDirections left (hs n) (hb n)))))) atTop (𝓝 Q)) :
    Tendsto (fun n ↦ observationLaw (μ n) ((hg n).prodMk
      (measurable_orderedSelectedScaledSharedBlockEigenlineRows left (hs n) (hb n))))
      atTop (𝓝 (orderedSquaredGaussianProjectionRowsWithGeometryLaw Q)) := by
  let P j := observationLaw (μ j) ((hg j).prodMk
    (measurable_orderedSelectedScaledSharedBlockEigenlineRows left (hs j) (hb j)))
  apply tendsto_probabilityMeasure_of_orderedPrefixes P _
  intro m
  rw [map_orderedSquaredGaussianProjectionRowsWithGeometryLaw_prefix]
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_atTop.mp hW) m)
  let T (j : ℕ) := j + N
  let μ' j : Measure (BandMatrix ((W ∘ T) j + 2) ((L ∘ T) j)) := μ (T j)
  let : ∀ j, IsProbabilityMeasure (μ' j) := fun j ↦ inferInstanceAs (IsProbabilityMeasure (μ (T j)))
  have hH j : m ≤ W (T j) + 2 := (hN _ (Nat.le_add_left N j)).trans (Nat.le_add_right _ _)
  let e (j : ℕ) (_ : Fin (L (T j))) := finiteRowPrefixEmbedding (hH j)
  have hT : Tendsto T atTop atTop := tendsto_add_atTop_nat N
  have h := tendsto_selectedScaledSharedBlockMultiRowShares_with_geometry (W ∘ T) (L ∘ T) (hW.comp hT)
    μ' (fun j ↦ hInv (T j)) (fun j ↦ hSupport (T j)) left
    (fun j ↦ hs (T j)) (fun j ↦ hsInv (T j)) (fun j ↦ hg (T j)) (fun j ↦ hgInv (T j))
    (fun j ↦ hb (T j)) (fun j ↦ hbInv (T j)) e (hCov.comp hT)
  exact (tendsto_add_atTop_iff_nat N).mp (h.congr fun j ↦ by
    apply ProbabilityMeasure.toMeasure_injective
    let A' := BandMatrix (W (T j) + 2) (L (T j))
    let F (x : A') : X × (Fin m → I → ℝ) :=
      (g (T j) x, selectedScaledSharedBlockMultiRowShares left (s (T j)) (b (T j)) (e j) x)
    let D (x : A') := (g (T j) x, orderedSelectedScaledSharedBlockEigenlineRows left (s (T j)) (b (T j)) x)
    let G : X × (ℕ → I → ℝ) → X × (Fin m → I → ℝ) := readOrderedPrefix m
    have hD : Measurable D := (hg (T j)).prodMk
      (measurable_orderedSelectedScaledSharedBlockEigenlineRows left (hs (T j)) (hb (T j)))
    have hG : Measurable G := (continuous_readOrderedPrefix m).measurable
    change (μ (T j)).map F = ((μ (T j)).map D).map G
    have hEq : F = G ∘ D := funext fun x ↦ Prod.ext rfl
      (orderedSelectedScaledSharedBlockEigenlineRows_prefix (hH j) left (s (T j)) (b (T j)) x).symm
    exact (congrArg ((μ (T j)).map) hEq).trans (Measure.map_map hG hD).symm)


end NHBandPoisson
