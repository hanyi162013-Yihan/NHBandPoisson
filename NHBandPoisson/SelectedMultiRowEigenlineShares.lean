module

public import NHBandPoisson.SelectedSameRowEigenlineShares
public import NHBandPoisson.HaarProjectionRowsLimit
public import NHBandPoisson.JointProjectiveSpectralWeight

/-! Fixed distinct rows of one invariantly selected block are rotated
by the same Haar unitary, with every selected eigenline read in every row. -/

@[expose] public section

noncomputable section

open Function MeasureTheory
open scoped Matrix ComplexConjugate

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I R : Type*} [Fintype I] [Fintype R]
variable {n L : ℕ}

local notation "A" => BandMatrix (n + 2) L
local notation "Index" => Fin (Fintype.card (Site (n + 2) L))

def squaredProjectionRows (z : Matrix R I ℂ) : Matrix R I ℝ :=
  fun r j ↦ ‖z r j‖ ^ 2

theorem continuous_squaredProjectionRows : Continuous (squaredProjectionRows (R := R) (I := I)) :=
  continuous_pi fun r ↦ continuous_pi fun j ↦
    (((continuous_apply j).comp (continuous_apply r)).norm).pow 2

def conjSelectedNormalizedBlockDirections (left : I → Bool) (s : I → A → Index)
    (b : A → Fin L) (x : A) : I → Fin (n + 2) → ℂ :=
  fun j k ↦ conj (selectedNormalizedBlockDirections left s b x j k)

theorem measurable_conjSelectedNormalizedBlockDirections
    (left : I → Bool) {s : I → A → Index} (hs : ∀ j, Measurable (s j))
    {b : A → Fin L} (hb : Measurable b) :
    Measurable (conjSelectedNormalizedBlockDirections left s b) := by
  have h := measurable_selectedNormalizedBlockDirections left hs hb
  exact measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun k ↦
    Complex.continuous_conj.measurable.comp ((measurable_pi_apply k).comp ((measurable_pi_apply j).comp h))

theorem directionLengthSq_conjSelectedNormalizedBlockDirections_eq_one
    (left : I → Bool) (s : I → A → Index) (b : A → Fin L)
    {x : A} (hx : HasPositiveOrientedBlockRepresentatives x) (j : I) :
    directionLengthSq (conjSelectedNormalizedBlockDirections left s b x j) = 1 :=
  (directionLengthSq_conj _).trans (directionLengthSq_selectedNormalizedBlockDirections_eq_one left s b hx j)

def selectedScaledMultiRowEigenlineShares (left : I → Bool) (s : I → A → Index)
    (b : A → Fin L) (e : R ↪ Fin (n + 2)) (x : A) : Matrix R I ℝ :=
  fun r ↦ selectedScaledSameRowEigenlineShares left s b (e r) x

theorem measurable_selectedScaledMultiRowEigenlineShares
    (left : I → Bool) {s : I → A → Index} (hs : ∀ j, Measurable (s j))
    {b : A → Fin L} (hb : Measurable b) (e : R ↪ Fin (n + 2)) :
    Measurable (selectedScaledMultiRowEigenlineShares left s b e) :=
  measurable_pi_iff.mpr fun r ↦ measurable_selectedScaledSameRowEigenlineShares left hs hb (e r)

theorem squaredProjectionRows_scaledHaarProjectionRows_conj
    (a : I → Fin (n + 2) → ℂ) (e : R ↪ Fin (n + 2)) (U : ComplexUnitary (Fin (n + 2))) :
    squaredProjectionRows (scaledHaarProjectionRows (fun j k ↦ conj (a j k)) e U) =
      fun r ↦ scaledHaarSameRowProjectionFamily n a (e r) U := by
  ext r j
  have hSum :
      complexProjectionRows (fun j k ↦ conj (a j k))
        ((Real.sqrt ((n + 2 : ℕ) : ℝ) : ℂ) • unitaryRowFrame e U) r j =
      (Real.sqrt ((n + 2 : ℕ) : ℝ) : ℂ) * ∑ k, U.val (e r) k * a j k := by
    simp only [complexProjectionRows, complexProjectionFamily, Complex.conj_conj, Matrix.smul_apply, smul_eq_mul,
      unitaryRowFrame, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  change ‖complexProjectionRows _ _ r j‖ ^ 2 = _
  rw [hSum, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
  exact rfl

variable [DecidableEq I] [DecidableEq R]

set_option maxHeartbeats 5300000 in
theorem observationLaw_selectedScaledMultiRowEigenlineShares_eq_haar
    {X : Type*} [MeasurableSpace X]
    (μ : Measure A) [IsProbabilityMeasure μ]
    (hμ : ∀ U : BlockUnitaryFamily (n + 2) L, μ.map (unitaryBlockConjugation U) = μ)
    (hSupport : ∀ᵐ x ∂μ, HasPositiveOrientedBlockRepresentatives x)
    (left : I → Bool) {s : I → A → Index} (hs : ∀ j, Measurable (s j))
    (hsInv : ∀ j U x, s j (unitaryBlockConjugation U x) = s j x)
    {g : A → X} (hg : Measurable g) (hgInv : ∀ U x, g (unitaryBlockConjugation U x) = g x)
    {b : A → Fin L} (hb : Measurable b) (hbInv : ∀ U x, b (unitaryBlockConjugation U x) = b x)
    (e : R ↪ Fin (n + 2)) :
    observationLaw μ (hg.prodMk (measurable_selectedScaledMultiRowEigenlineShares left hs hb e)) =
      observationLaw (μ.prod (complexUnitaryHaar (Fin (n + 2))))
        ((hg.comp measurable_fst).prodMk (continuous_squaredProjectionRows.measurable.comp
          ((continuous_scaledHaarProjectionRows_joint e).measurable.comp
            (((measurable_conjSelectedNormalizedBlockDirections left hs hb).comp measurable_fst).prodMk
              measurable_snd)))) := by
  let B := BlockUnitaryFamily (n + 2) L
  let H := ComplexUnitary (Fin (n + 2))
  let ν := blockUnitaryHaar (n + 2) L
  let κ := complexUnitaryHaar (Fin (n + 2))
  let ρ (p : A × B) := unitaryBlockConjugation p.2 p.1
  let T := selectedScaledMultiRowEigenlineShares left s b e
  let a := conjSelectedNormalizedBlockDirections left s b
  let F (p : A × B) := T (ρ p)
  let G (p : A × H) := squaredProjectionRows (scaledHaarProjectionRows (a p.1) e p.2)
  have hρ : Measurable ρ := measurable_unitaryBlockConjugation_joint
  have hρMap : (μ.prod ν).map ρ = μ := map_prod_stateEndomorphism_of_invariant μ ν ρ hρ hμ
  have hT : Measurable T := measurable_selectedScaledMultiRowEigenlineShares left hs hb e
  have hF : Measurable F := hT.comp hρ
  have hG : Measurable G := continuous_squaredProjectionRows.measurable.comp
    ((continuous_scaledHaarProjectionRows_joint e).measurable.comp
      (((measurable_conjSelectedNormalizedBlockDirections left hs hb).comp measurable_fst).prodMk measurable_snd))
  have hFibre : ∀ᵐ x ∂μ, ν.map (fun U : B ↦ F (x, U)) = κ.map (fun U : H ↦ G (x, U)) := by
    filter_upwards [hSupport] with x hx
    have hRead : (fun U : B ↦ F (x, U)) = (fun U : H ↦ G (x, U)) ∘ Function.eval (b x) := by
      funext U
      change F (x, U) = squaredProjectionRows (scaledHaarProjectionRows (a x) e (U (b x)))
      rw [show a x = fun j k ↦ conj (selectedNormalizedBlockDirections left s b x j k) from rfl,
        squaredProjectionRows_scaledHaarProjectionRows_conj]
      ext r j
      obtain ⟨v, hv, hvb⟩ := hx (left j) (s j x)
      let z := (indexedOrientedEigenpair (left j) (s j x) x).1
      have hP : indexedOrientedEigenpair (left j) (s j x) x = (z, lineProjector v) := Prod.ext rfl hv
      obtain ⟨phase, hPhase, hDir⟩ := normalizedBlockProjectorDirection_lineProjector (b x) (hvb (b x))
      dsimp only [F, T, ρ, selectedScaledMultiRowEigenlineShares, scaledHaarSameRowProjectionFamily,
        selectedScaledSameRowEigenlineShares, selectedOrientedEigenlineCoordinateShare, selectedNormalizedBlockDirections]
      rw [hsInv, hbInv, indexedOrientedEigenpair_unitaryBlockConjugation, hP,
        unitaryBlockMark_lineProjector_coordinateShare_eq n z v hvb (b x) (e r) U, hDir,
        unitaryRotatedCoordinateShare_unit_phase hPhase]
    have hEval := measurePreserving_eval (fun _ : Fin L ↦ κ) (b x)
    have hGx : Measurable (fun U : H ↦ G (x, U)) := hG.comp measurable_prodMk_left
    rw [hRead, ← Measure.map_map hGx hEval.measurable,
      show ν.map (Function.eval (b x)) = κ from hEval.map_eq]
  apply ProbabilityMeasure.toMeasure_injective
  change μ.map (fun x ↦ (g x, T x)) = (μ.prod κ).map (fun p : A × H ↦ (g p.1, G p))
  calc
    _ = ((μ.prod ν).map ρ).map (fun x ↦ (g x, T x)) := by rw [hρMap]
    _ = (μ.prod ν).map (fun p : A × B ↦ (g p.1, F p)) := by
      rw [Measure.map_map (hg.prodMk hT) hρ]
      congr 1
      funext p
      exact Prod.ext (hgInv p.2 p.1) rfl
    _ = _ := map_prod_of_matching_fibre_laws μ ν κ hg hF hG hFibre

end NHBandPoisson
