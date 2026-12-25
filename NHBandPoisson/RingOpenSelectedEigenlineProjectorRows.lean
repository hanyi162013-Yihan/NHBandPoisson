module

public import NHBandPoisson.NormalizedEigenlineProjectorEntries
public import NHBandPoisson.HaarSharedBlockProjectionRows

/-! A common within-block rotation gives an exact joint projector law
for any choice of rows and radial eigenlines from the ring and open views. -/

@[expose] public section

noncomputable section

open Function MeasureTheory
open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I R : Type*} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
variable {n L : ℕ}

local notation "A" => BandMatrix (n + 2) L
local notation "Index" => Fin (Fintype.card (Site (n + 2) L))

def complexProjectionRowProjectors (x : Matrix R I ℂ) : R × R → I → ℂ :=
  fun p j ↦ x p.1 j * conj (x p.2 j)

omit [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R] in
theorem continuous_complexProjectionRowProjectors : Continuous (complexProjectionRowProjectors (I := I) (R := R)) :=
  continuous_pi fun p ↦ continuous_pi fun j ↦
    (continuous_id.matrix_elem p.1 j).mul (Complex.continuous_conj.comp (continuous_id.matrix_elem p.2 j))

theorem scaledHaarProjectionRows_conj_apply (a : I → Fin (n + 2) → ℂ)
    (e : R ↪ Fin (n + 2)) (U : ComplexUnitary (Fin (n + 2))) (r : R) (j : I) :
    scaledHaarProjectionRows (fun j k ↦ conj (a j k)) e U r j =
      (Real.sqrt ((n + 2 : ℕ) : ℝ) : ℂ) * (U.val *ᵥ a j) (e r) := by
  change complexProjectionRows (fun j k ↦ conj (a j k))
    ((Real.sqrt ((n + 2 : ℕ) : ℝ) : ℂ) • unitaryRowFrame e U) r j = _
  simp only [complexProjectionRows, complexProjectionFamily, Complex.conj_conj, Matrix.smul_apply,
    smul_eq_mul, unitaryRowFrame, Matrix.mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem complexProjectionRowProjectors_scaledHaarSharedBlockProjectionRows
    (b : I → Fin L) (a : I → Fin (n + 2) → ℂ) (e : Fin L → R ↪ Fin (n + 2))
    (U : BlockUnitaryFamily (n + 2) L) (p : R × R) (j : I) :
    complexProjectionRowProjectors (scaledHaarSharedBlockProjectionRows b (fun j k ↦ conj (a j k)) e U) p j =
      ((n + 2 : ℕ) : ℂ) * complexDirectionProjector ((U (b j)).val *ᵥ a j) (e (b j) p.1) (e (b j) p.2) := by
  let c := Real.sqrt ((n + 2 : ℕ) : ℝ)
  let w := (U (b j)).val *ᵥ a j
  let f := e (b j)
  change scaledHaarProjectionRows (fun j k ↦ conj (a j k)) f (U (b j)) p.1 j *
      conj (scaledHaarProjectionRows (fun j k ↦ conj (a j k)) f (U (b j)) p.2 j) = _
  rw [scaledHaarProjectionRows_conj_apply, scaledHaarProjectionRows_conj_apply, map_mul, Complex.conj_ofReal]
  have hC : (c : ℂ) ^ 2 = ((n + 2 : ℕ) : ℂ) := by exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (n + 2))
  change ((c : ℂ) * w (f p.1)) * ((c : ℂ) * conj (w (f p.2))) = _ * (w (f p.1) * conj (w (f p.2)))
  rw [← hC]
  ring

def selectedOrientedEigenlineProjectorEntry (left : Bool) (s : A → Index)
    (b : Fin L) (r t : Fin (n + 2)) (x : A) : ℂ :=
  blockNormalizedEigenlineProjector (indexedOrientedEigenpair left (s x) x).2 b r t

theorem measurable_selectedOrientedEigenlineProjectorEntry (left : Bool) {s : A → Index}
    (hs : Measurable s) (b : Fin L) (r t : Fin (n + 2)) :
    Measurable (selectedOrientedEigenlineProjectorEntry left s b r t) :=
  ((measurable_pi_apply t).comp ((measurable_pi_apply r).comp (measurable_blockNormalizedEigenlineProjector b))).comp
    (measurable_snd.comp (measurable_selectedReadout hs (measurable_indexedOrientedEigenpair left)))

def selectedRingOpenEigenlineProjectorRows (ordinaryOpen left : I → Bool) (s : I → A → Index)
    (b : I → A → Fin L) (e : Fin L → R ↪ Fin (n + 2)) (x : A) : R × R → I → ℂ :=
  fun p j ↦ ((n + 2 : ℕ) : ℂ) *
    selectedOrientedEigenlineProjectorEntry (left j) (s j) (b j x) (e (b j x) p.1) (e (b j x) p.2)
      (cutPairView x (ordinaryOpen j))

theorem measurable_selectedRingOpenEigenlineProjectorRows
    (ordinaryOpen left : I → Bool) {s : I → A → Index} (hs : ∀ j, Measurable (s j))
    {b : I → A → Fin L} (hb : ∀ j, Measurable (b j)) (e : Fin L → R ↪ Fin (n + 2)) :
    Measurable (selectedRingOpenEigenlineProjectorRows ordinaryOpen left s b e) := by
  apply measurable_pi_iff.mpr
  intro p
  apply measurable_pi_iff.mpr
  intro j
  apply measurable_const.mul
  apply measurable_selectedReadout (f := fun b₀ x ↦
    selectedOrientedEigenlineProjectorEntry (left j) (s j) b₀ (e b₀ p.1) (e b₀ p.2)
      (cutPairView x (ordinaryOpen j))) (hb j)
  intro b₀
  exact (measurable_selectedOrientedEigenlineProjectorEntry (left j) (hs j) b₀ (e b₀ p.1) (e b₀ p.2)).comp
    (measurable_cutPairView _ _ (ordinaryOpen j))

set_option maxHeartbeats 5900000 in
theorem selectedRingOpenEigenlineProjectorRows_unitaryBlockConjugation
    (ordinaryOpen left : I → Bool) (s : I → A → Index)
    (hsInv : ∀ j U x, s j (unitaryBlockConjugation U x) = s j x)
    (b : I → A → Fin L) (hbInv : ∀ j U x, b j (unitaryBlockConjugation U x) = b j x)
    (e : Fin L → R ↪ Fin (n + 2)) {x : A}
    (hx : ∀ view, HasPositiveOrientedBlockRepresentatives (cutPairView x view))
    (U : BlockUnitaryFamily (n + 2) L) :
    selectedRingOpenEigenlineProjectorRows ordinaryOpen left s b e (unitaryBlockConjugation U x) =
      complexProjectionRowProjectors (scaledHaarSharedBlockProjectionRows (fun j ↦ b j x)
        (conjugateBlockDirections (ringOpenSelectedNormalizedDirections ordinaryOpen left s b) x) e U) := by
  funext p j
  change _ = complexProjectionRowProjectors (scaledHaarSharedBlockProjectionRows (fun i ↦ b i x)
    (fun i k ↦ conj (ringOpenSelectedNormalizedDirections ordinaryOpen left s b x i k)) e U) p j
  rw [complexProjectionRowProjectors_scaledHaarSharedBlockProjectionRows]
  let y := cutPairView x (ordinaryOpen j)
  obtain ⟨v, hv, hMass⟩ := hx (ordinaryOpen j) (left j) (s j y)
  let z := (indexedOrientedEigenpair (left j) (s j y) y).1
  have hP : indexedOrientedEigenpair (left j) (s j y) y = (z, lineProjector v) := Prod.ext rfl hv
  obtain ⟨phase, hPhase, hDir⟩ := normalizedBlockProjectorDirection_lineProjector (b j x) (hMass (b j x))
  simp only [selectedRingOpenEigenlineProjectorRows, hbInv, cutPairView_unitaryBlockConjugation,
    selectedOrientedEigenlineProjectorEntry, hsInv, indexedOrientedEigenpair_unitaryBlockConjugation]
  change _ = ((n + 2 : ℕ) : ℂ) *
    complexDirectionProjector ((U (b j x)).val *ᵥ normalizedBlockProjectorDirection (b j x)
      (indexedOrientedEigenpair (left j) (s j y) y).2) (e (b j x) p.1) (e (b j x) p.2)
  rw [hP, blockNormalizedEigenlineProjector_unitaryBlockMark_lineProjector U z v (b j x) (hMass (b j x)),
    hDir, Matrix.mulVec_smul, complexDirectionProjector_smul_of_unit hPhase]

end NHBandPoisson
