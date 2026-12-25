module

public import NHBandPoisson.BlockEigenlineShareCovariance
public import NHBandPoisson.FibreCovarianceConstantMeans
public import NHBandPoisson.FamilyAnchorDirectionVariation

/-! A jointly selected pair of eigenlines keeps its shared-block
coordinate covariance under any invariant probability law. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Matrix

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {W L : ℕ}

local notation "Index" => Fin (Fintype.card (Site W L))

def selectedOrientedEigenlineCoordinateShare (left : Bool) (select : BandMatrix W L → Index)
    (b : Fin L) (i : Fin W) (A : BandMatrix W L) : ℝ :=
  eigenlineCoordinateShares (indexedOrientedEigenpair left (select A) A).2 b i

theorem measurable_selectedOrientedEigenlineCoordinateShare (left : Bool) {select : BandMatrix W L → Index}
    (hSelect : Measurable select) (b : Fin L) (i : Fin W) :
    Measurable (selectedOrientedEigenlineCoordinateShare left select b i) :=
  ((measurable_pi_apply i).comp ((measurable_pi_apply b).comp measurable_eigenlineCoordinateShares)).comp
    (measurable_snd.comp (measurable_selectedReadout hSelect (measurable_indexedOrientedEigenpair left)))

theorem eigenlineCoordinateShare_lineProjector_mem_Icc (v : BandVector W L) (b : Fin L)
    (hv : 0 < blockMass v b) (i : Fin W) : eigenlineCoordinateShares (lineProjector v) b i ∈ Icc (0 : ℝ) 1 := by
  unfold eigenlineCoordinateShares
  rw [lineProjector_apply_diag, markedBlockMass_lineProjector]
  exact ⟨div_nonneg (sq_nonneg _) hv.le, (div_le_one hv).mpr
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖v (b, j)‖) (Finset.mem_univ i))⟩

variable {n : ℕ}

set_option maxHeartbeats 2200000 in
theorem covariance_selectedOrientedEigenlineCoordinateShare_of_invariant
    (μ : Measure (BandMatrix (n + 2) L)) [IsProbabilityMeasure μ]
    (hμ : ∀ U : BlockUnitaryFamily (n + 2) L, μ.map (unitaryBlockConjugation U) = μ)
    (hSupport : ∀ᵐ A ∂μ, HasPositiveOrientedBlockRepresentatives A)
    (left left' : Bool) {s t : BandMatrix (n + 2) L → Fin (Fintype.card (Site (n + 2) L))}
    (hs : Measurable s) (ht : Measurable t)
    (hsInv : ∀ U A, s (unitaryBlockConjugation U A) = s A)
    (htInv : ∀ U A, t (unitaryBlockConjugation U A) = t A)
    (b : Fin L) (i j : Fin (n + 2)) :
    let W : ℝ := n + 2
    let r A := blockProjectorDirectionOverlap (indexedOrientedEigenpair left (s A) A).2
      (indexedOrientedEigenpair left' (t A) A).2 b
    covariance (selectedOrientedEigenlineCoordinateShare left s b i)
      (selectedOrientedEigenlineCoordinateShare left' t b j) μ =
      ∫ A, if i = j then (W * r A - 1) / (W ^ 2 * (W + 1))
        else (1 - W * r A) / (W ^ 2 * (W - 1) * (W + 1)) ∂μ := by
  intro W r
  let ν := blockUnitaryHaar (n + 2) L
  let ρ (p : BandMatrix (n + 2) L × BlockUnitaryFamily (n + 2) L) := unitaryBlockConjugation p.2 p.1
  have hρ : Measurable ρ := measurable_unitaryBlockConjugation_joint
  have hPres : MeasurePreserving ρ (μ.prod ν) μ :=
    ⟨hρ, map_prod_stateEndomorphism_of_invariant μ ν ρ hρ hμ⟩
  have hNorm (left₀ : Bool) {q : BandMatrix (n + 2) L → Fin (Fintype.card (Site (n + 2) L))}
      (k : Fin (n + 2)) : ∀ᵐ A ∂μ, ‖selectedOrientedEigenlineCoordinateShare left₀ q b k A‖ ≤ 1 := by
    filter_upwards [hSupport] with A hA
    obtain ⟨v, hv, hvb⟩ := hA left₀ (q A)
    unfold selectedOrientedEigenlineCoordinateShare
    rw [hv]
    have h := eigenlineCoordinateShare_lineProjector_mem_Icc v b (hvb b) k
    simpa only [Real.norm_of_nonneg h.1] using h.2
  have hF : MemLp (selectedOrientedEigenlineCoordinateShare left s b i) 2 μ :=
    MemLp.of_bound (measurable_selectedOrientedEigenlineCoordinateShare left hs b i).aestronglyMeasurable 1 (hNorm left i)
  have hG : MemLp (selectedOrientedEigenlineCoordinateShare left' t b j) 2 μ :=
    MemLp.of_bound (measurable_selectedOrientedEigenlineCoordinateShare left' ht b j).aestronglyMeasurable 1 (hNorm left' j)
  have hRead (left₀ : Bool) {q : BandMatrix (n + 2) L → Fin (Fintype.card (Site (n + 2) L))}
      (hInv : ∀ U A, q (unitaryBlockConjugation U A) = q A) (k : Fin (n + 2)) (A : BandMatrix (n + 2) L)
      (U : BlockUnitaryFamily (n + 2) L) :
      selectedOrientedEigenlineCoordinateShare left₀ q b k (ρ (A, U)) =
        eigenlineCoordinateShares (unitaryBlockMark U (indexedOrientedEigenpair left₀ (q A) A)).2 b k := by
    unfold selectedOrientedEigenlineCoordinateShare
    change eigenlineCoordinateShares (indexedOrientedEigenpair left₀ (q (unitaryBlockConjugation U A))
      (unitaryBlockConjugation U A)).2 b k = _
    rw [hInv, indexedOrientedEigenpair_unitaryBlockConjugation]
  have hMean (left₀ : Bool) {q : BandMatrix (n + 2) L → Fin (Fintype.card (Site (n + 2) L))}
      (hInv : ∀ U A, q (unitaryBlockConjugation U A) = q A) (k : Fin (n + 2)) :
      ∀ᵐ A ∂μ, (∫ U, selectedOrientedEigenlineCoordinateShare left₀ q b k (ρ (A, U)) ∂ν) = 1 / W := by
    filter_upwards [hSupport] with A hA
    obtain ⟨v, hv, hvb⟩ := hA left₀ (q A)
    let z := (indexedOrientedEigenpair left₀ (q A) A).1
    have hP : indexedOrientedEigenpair left₀ (q A) A = (z, lineProjector v) := Prod.ext rfl hv
    simp_rw [hRead left₀ hInv k A, hP]
    exact integral_unitaryBlockMark_lineProjector_coordinateShare n z v hvb b k
  rw [covariance_eq_integral_rotated_fibre_of_constant_means μ ν hPres hF hG
    (hMean left hsInv i) (hMean left' htInv j)]
  apply integral_congr_ae
  filter_upwards [hSupport] with A hA
  obtain ⟨v, hv, hvb⟩ := hA left (s A)
  obtain ⟨w, hw, hwb⟩ := hA left' (t A)
  let z := (indexedOrientedEigenpair left (s A) A).1
  let z' := (indexedOrientedEigenpair left' (t A) A).1
  have hP : indexedOrientedEigenpair left (s A) A = (z, lineProjector v) := Prod.ext rfl hv
  have hQ : indexedOrientedEigenpair left' (t A) A = (z', lineProjector w) := Prod.ext rfl hw
  simp_rw [hRead left hsInv i A, hRead left' htInv j A, hP, hQ]
  have hr : r A = blockProjectorDirectionOverlap (lineProjector v) (lineProjector w) b := by dsimp [r]; rw [hv, hw]
  rw [hr]
  exact covariance_unitaryBlockMark_lineProjector_coordinateShare n z z' v w hvb hwb b i j

private theorem scale_integral_shared_coordinate_covariance
    {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    {r : A → ℝ} (hInt : Integrable r μ) (W : ℝ) (hW : 1 < W) (same : Prop) [Decidable same] :
    W * (W * ∫ A, if same then (W * r A - 1) / (W ^ 2 * (W + 1))
        else (1 - W * r A) / (W ^ 2 * (W - 1) * (W + 1)) ∂μ) =
      if same then (W * (∫ A, r A ∂μ) - 1) / (W + 1)
        else (1 - W * (∫ A, r A ∂μ)) / ((W - 1) * (W + 1)) := by
  have h₀ : W ≠ 0 := by linarith
  have h₁ : W - 1 ≠ 0 := by linarith
  have h₂ : W + 1 ≠ 0 := by linarith
  by_cases hs : same
  · simp only [if_pos hs, ite_true]
    rw [integral_div, integral_sub (hInt.const_mul W) (integrable_const 1), integral_const_mul,
      integral_const, probReal_univ, one_smul]
    field_simp
  · simp only [ite_eq_right hs]
    rw [integral_div, integral_sub (integrable_const 1) (hInt.const_mul W), integral_const_mul,
      integral_const, probReal_univ, one_smul]
    field_simp

set_option maxHeartbeats 4500000 in
theorem covariance_scaled_selectedOrientedEigenlineCoordinateShare_of_invariant
    (μ : Measure (BandMatrix (n + 2) L)) [IsProbabilityMeasure μ]
    (hμ : ∀ U : BlockUnitaryFamily (n + 2) L, μ.map (unitaryBlockConjugation U) = μ)
    (hSupport : ∀ᵐ A ∂μ, HasPositiveOrientedBlockRepresentatives A)
    (left left' : Bool) {s t : BandMatrix (n + 2) L → Fin (Fintype.card (Site (n + 2) L))}
    (hs : Measurable s) (ht : Measurable t)
    (hsInv : ∀ U A, s (unitaryBlockConjugation U A) = s A)
    (htInv : ∀ U A, t (unitaryBlockConjugation U A) = t A)
    (b : Fin L) (i j : Fin (n + 2)) :
    let W : ℝ := n + 2
    let r A := blockProjectorDirectionOverlap (indexedOrientedEigenpair left (s A) A).2
      (indexedOrientedEigenpair left' (t A) A).2 b
    let rMean := ∫ A, r A ∂μ
    covariance (fun A ↦ W * selectedOrientedEigenlineCoordinateShare left s b i A)
      (fun A ↦ W * selectedOrientedEigenlineCoordinateShare left' t b j A) μ =
      if i = j then (W * rMean - 1) / (W + 1) else (1 - W * rMean) / ((W - 1) * (W + 1)) := by
  intro W r rMean
  have hP {q : BandMatrix (n + 2) L → Fin (Fintype.card (Site (n + 2) L))}
      (hq : Measurable q) (left₀ : Bool) : Measurable (fun A ↦ (indexedOrientedEigenpair left₀ (q A) A).2) :=
    measurable_snd.comp (measurable_selectedReadout hq (measurable_indexedOrientedEigenpair left₀))
  have hr : Measurable r := (measurable_blockProjectorDirectionOverlap b).comp ((hP hs left).prodMk (hP ht left'))
  have hR : ∀ᵐ A ∂μ, r A ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [hSupport] with A hA
    obtain ⟨v, hv, hvb⟩ := hA left (s A)
    obtain ⟨w, hw, hwb⟩ := hA left' (t A)
    dsimp [r]
    rw [hv, hw]
    exact blockProjectorDirectionOverlap_lineProjector_mem_Icc v w b (hvb b) (hwb b)
  have hInt : Integrable r μ := Integrable.of_bound hr.aestronglyMeasurable 1
    (hR.mono fun A h ↦ (Real.norm_of_nonneg h.1).symm ▸ h.2)
  have h := covariance_selectedOrientedEigenlineCoordinateShare_of_invariant μ hμ hSupport left left'
    hs ht hsInv htInv b i j
  change covariance (selectedOrientedEigenlineCoordinateShare left s b i)
    (selectedOrientedEigenlineCoordinateShare left' t b j) μ =
      ∫ A, if i = j then (W * r A - 1) / (W ^ 2 * (W + 1))
        else (1 - W * r A) / (W ^ 2 * (W - 1) * (W + 1)) ∂μ at h
  rw [covariance_const_mul_left, covariance_const_mul_right, h]
  exact scale_integral_shared_coordinate_covariance μ hInt W (by dsimp [W]; linarith [Nat.cast_nonneg (α := ℝ) n]) (i = j)

end NHBandPoisson
