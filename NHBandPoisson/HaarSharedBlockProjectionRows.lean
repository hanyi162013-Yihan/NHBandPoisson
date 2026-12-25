module

public import NHBandPoisson.GaussianBlockRowArray
public import NHBandPoisson.HaarProjectionRowsLimit

/-! Several distinct Haar rows may be read in any selected block.
The finite-width Gaussian coupling normalizes each block separately. -/

@[expose] public section

noncomputable section

open Function MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I R : Type*} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
variable {n L : ℕ}

local notation "C" => (Fin (n + 2) → ℂ)
local notation "Z" => (Fin L → Matrix R (Fin (n + 2)) ℂ)

def sharedBlockProjectionRows (b : I → Fin L) (a : I → C) (z : Z) : Matrix R I ℂ :=
  fun r j ↦ complexProjectionRows a (z (b j)) r j

theorem sharedBlockProjectionRows_eq_flatten
    (b : I → Fin L) (a : I → C) (z : Z) :
    sharedBlockProjectionRows b a z =
      complexProjectionRows (directionsSupportedOnSelectedBlocks b a) (flattenGaussianBlockRowArray z) := by
  ext r j
  exact (complexProjectionFamily_directionsSupportedOnSelectedBlocks b a (fun k ↦ z k r) j).symm

theorem measurable_sharedBlockProjectionRows
    {Ω : Type*} [MeasurableSpace Ω] {b : Ω → I → Fin L} (hb : Measurable b)
    {a : Ω → I → C} (ha : Measurable a) :
    Measurable (fun p : Ω × Z ↦ sharedBlockProjectionRows (b p.1) (a p.1) p.2) := by
  simp_rw [sharedBlockProjectionRows_eq_flatten]
  exact continuous_complexProjectionRows_joint.measurable.comp
    (((measurable_directionsSupportedOnSelectedBlocks hb ha).comp measurable_fst).prodMk
      ((measurePreserving_flattenGaussianBlockRowArray n L).measurable.comp measurable_snd))

def normalizeGaussianRowFrame {W : ℕ} (z : Matrix R (Fin W) ℂ) :
    Matrix R (Fin W) ℂ :=
  inverseSqrtComplexRowGramAverage z * z

theorem measurable_normalizeGaussianRowFrame {W : ℕ} :
    Measurable (normalizeGaussianRowFrame (R := R) (W := W)) := by
  have hMul : Continuous (fun p : Matrix R R ℂ × Matrix R (Fin W) ℂ ↦ p.1 * p.2) :=
    continuous_fst.matrix_mul continuous_snd
  exact hMul.measurable.comp ((measurable_inverseSqrtComplexRowGramAverage W).prodMk measurable_id)

def normalizedGaussianSharedBlockProjectionRows (b : I → Fin L) (a : I → C) (z : Z) : Matrix R I ℂ :=
  sharedBlockProjectionRows b a (fun k ↦ normalizeGaussianRowFrame (z k))

theorem measurable_normalizedGaussianSharedBlockProjectionRows
    {Ω : Type*} [MeasurableSpace Ω] {b : Ω → I → Fin L} (hb : Measurable b)
    {a : Ω → I → C} (ha : Measurable a) :
    Measurable (fun p : Ω × Z ↦ normalizedGaussianSharedBlockProjectionRows (b p.1) (a p.1) p.2) := by
  let N (z : Z) : Z := fun k ↦ normalizeGaussianRowFrame (z k)
  have hN : Measurable N := measurable_pi_iff.mpr fun k ↦
    measurable_normalizeGaussianRowFrame.comp (measurable_pi_apply k)
  exact (measurable_sharedBlockProjectionRows (R := R) hb ha).comp
    (measurable_fst.prodMk (hN.comp measurable_snd))

def scaledHaarSharedBlockProjectionRows
    (b : I → Fin L) (a : I → C) (e : Fin L → R ↪ Fin (n + 2))
    (U : BlockUnitaryFamily (n + 2) L) : Matrix R I ℂ :=
  sharedBlockProjectionRows b a (fun k ↦ (Real.sqrt ((n + 2 : ℕ) : ℝ) : ℂ) • unitaryRowFrame (e k) (U k))

theorem measurable_scaledHaarSharedBlockProjectionRows
    {Ω : Type*} [MeasurableSpace Ω] {b : Ω → I → Fin L} (hb : Measurable b)
    {a : Ω → I → C} (ha : Measurable a) (e : Fin L → R ↪ Fin (n + 2)) :
    Measurable (fun p : Ω × BlockUnitaryFamily (n + 2) L ↦
      scaledHaarSharedBlockProjectionRows (b p.1) (a p.1) e p.2) := by
  let N (U : BlockUnitaryFamily (n + 2) L) : Z :=
    fun k ↦ (Real.sqrt ((n + 2 : ℕ) : ℝ) : ℂ) • unitaryRowFrame (e k) (U k)
  have hN : Measurable N := measurable_pi_iff.mpr fun k ↦
    (((continuous_const (y := (Real.sqrt ((n + 2 : ℕ) : ℝ) : ℂ))).smul
      (continuous_unitaryRowFrame (e k))).measurable.comp (measurable_pi_apply k))
  exact (measurable_sharedBlockProjectionRows (R := R) hb ha).comp
    (measurable_fst.prodMk (hN.comp measurable_snd))

set_option maxHeartbeats 3500000 in
theorem map_scaledHaarSharedBlockProjectionRows_eq_normalizedGaussian
    (b : I → Fin L) (a : I → C) (e : Fin L → R ↪ Fin (n + 2)) :
    (blockUnitaryHaar (n + 2) L).map (scaledHaarSharedBlockProjectionRows b a e) =
      (gaussianBlockRowArrayLaw R n L).map (normalizedGaussianSharedBlockProjectionRows b a) := by
  let γ := circularGaussianRowArrayLaw R (Fin (n + 2)) (1 / 2)
  let ν := complexUnitaryHaar (Fin (n + 2))
  let K := γ.map (normalizeGaussianRowFrame (R := R))
  let N (z : Z) : Z := fun k ↦ normalizeGaussianRowFrame (z k)
  let H (U : BlockUnitaryFamily (n + 2) L) : Z :=
    fun k ↦ (Real.sqrt ((n + 2 : ℕ) : ℝ) : ℂ) • unitaryRowFrame (e k) (U k)
  let T := sharedBlockProjectionRows (R := R) b a
  have hN : MeasurePreserving N (gaussianBlockRowArrayLaw R n L) (Measure.pi fun _ : Fin L ↦ K) :=
    measurePreserving_pi _ _ fun _ ↦ ⟨measurable_normalizeGaussianRowFrame, rfl⟩
  have hH : MeasurePreserving H (blockUnitaryHaar (n + 2) L) (Measure.pi fun _ : Fin L ↦ K) :=
    measurePreserving_pi _ _ fun k ↦ ⟨((continuous_const (y := (Real.sqrt ((n + 2 : ℕ) : ℝ) : ℂ))).smul
      (continuous_unitaryRowFrame (e k))).measurable, map_scaled_haarRowFrame_eq_gaussianFactor (by omega) (e k)⟩
  have hT : Measurable T := by
    change Measurable (sharedBlockProjectionRows b a)
    rw [show sharedBlockProjectionRows (R := R) b a =
      fun z ↦ complexProjectionRows (directionsSupportedOnSelectedBlocks b a) (flattenGaussianBlockRowArray z)
      from funext (sharedBlockProjectionRows_eq_flatten b a)]
    exact continuous_complexProjectionRows_joint.measurable.comp
      (measurable_const.prodMk (measurePreserving_flattenGaussianBlockRowArray n L).measurable)
  change (blockUnitaryHaar (n + 2) L).map (T ∘ H) = (gaussianBlockRowArrayLaw R n L).map (T ∘ N)
  rw [← Measure.map_map hT hH.measurable, ← Measure.map_map hT hN.measurable, hH.map_eq, hN.map_eq]

end NHBandPoisson
