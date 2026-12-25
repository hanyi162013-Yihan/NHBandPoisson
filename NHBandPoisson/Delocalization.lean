module

public import NHBandPoisson.Model
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Topology.Instances.Matrix

/-! The bulk events and the two asymptotic assertions of Theorem 1.1. -/

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators ENNReal Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

noncomputable def blockMass (v : BandVector W ℓ) (b : Fin ℓ) : ℝ :=
  ∑ a : Fin W, ‖v (b, a)‖ ^ 2

noncomputable def totalMass (v : BandVector W ℓ) : ℝ :=
  ∑ b : Fin ℓ, blockMass v b

theorem continuous_blockMass (b : Fin ℓ) :
    Continuous (fun v : BandVector W ℓ ↦ blockMass v b) := by
  unfold blockMass
  fun_prop

theorem continuous_totalMass : Continuous (totalMass (W := W) (ℓ := ℓ)) := by
  unfold totalMass
  exact continuous_finsetSum _ fun b _ ↦ continuous_blockMass b

theorem norm_le_one_of_totalMass_eq_one {v : BandVector W ℓ} (hv : totalMass v = 1) :
    ‖v‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_
  have hb : blockMass v i.1 ≤ totalMass v :=
    Finset.single_le_sum (f := blockMass v)
      (fun b _ ↦ Finset.sum_nonneg fun a _ ↦ sq_nonneg _) (Finset.mem_univ _)
  have ha : ‖v (i.1, i.2)‖ ^ 2 ≤ blockMass v i.1 :=
    Finset.single_le_sum (f := fun a ↦ ‖v (i.1, a)‖ ^ 2)
      (fun a _ ↦ sq_nonneg _) (Finset.mem_univ _)
  rw [hv] at hb
  have h := ha.trans hb
  have hn := norm_nonneg (v (i.1, i.2))
  change ‖v (i.1, i.2)‖ ≤ 1
  nlinarith

def bulk (δ : ℝ) : Set ℂ :=
  {z | ‖z‖ ^ 2 ≤ 1 - δ}

def RightEigenpair (A : BandMatrix W ℓ) (z : ℂ) (v : BandVector W ℓ) : Prop :=
  A *ᵥ v = z • v

/-- The paper's convention is v* A = z v*. -/
def LeftEigenpair (A : BandMatrix W ℓ) (z : ℂ) (v : BandVector W ℓ) : Prop :=
  RightEigenpair Aᴴ (Complex.conjCLE z) v

theorem leftEigenpair_iff_row (A : BandMatrix W ℓ) (z : ℂ) (v : BandVector W ℓ) :
    LeftEigenpair A z v ↔ star v ᵥ* A = z • star v := by
  have hconj : Complex.conjCLE z = star z := rfl
  constructor
  · intro he
    have hs := congrArg star (show Aᴴ *ᵥ v = Complex.conjCLE z • v from he)
    simpa only [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
      hconj, star_smul, star_star] using hs
  · intro he
    have hs := congrArg star he
    simpa only [LeftEigenpair, RightEigenpair, Matrix.star_vecMul,
      hconj, star_smul, star_star] using hs

/-- A matrix is in this event if some unit right bulk eigenvector exceeds the threshold. -/
def rightBad (δ : ℝ) (observable : BandVector W ℓ → ℝ) (t : ℝ) :
    Set (BandMatrix W ℓ) :=
  {A | ∃ z ∈ bulk δ, ∃ v, totalMass v = 1 ∧ RightEigenpair A z v ∧ t < observable v}

/-- Failure for at least one left or right bulk eigenvector. -/
def bad (δ : ℝ) (observable : BandVector W ℓ → ℝ) (t : ℝ) :
    Set (BandMatrix W ℓ) :=
  rightBad δ observable t ∪ Matrix.conjTranspose ⁻¹' rightBad δ observable t

theorem mem_bad_iff {δ t : ℝ} {observable : BandVector W ℓ → ℝ} {A : BandMatrix W ℓ} :
    A ∈ bad δ observable t ↔
      ∃ z ∈ bulk δ, ∃ v, totalMass v = 1 ∧
        (RightEigenpair A z v ∨ LeftEigenpair A z v) ∧ t < observable v := by
  change (A ∈ rightBad δ observable t ∨ Aᴴ ∈ rightBad δ observable t) ↔ _
  have hbulk (z : ℂ) : Complex.conjCLE z ∈ bulk δ ↔ z ∈ bulk δ := by
    simp [bulk]
  constructor
  · rintro (⟨z, hz, v, hv, he, ht⟩ | ⟨z, hz, v, hv, he, ht⟩)
    · exact ⟨z, hz, v, hv, Or.inl he, ht⟩
    · refine ⟨Complex.conjCLE z, (hbulk z).2 hz, v, hv, Or.inr ?_, ht⟩
      simpa [LeftEigenpair] using he
  · rintro ⟨z, hz, v, hv, he | he, ht⟩
    · exact Or.inl ⟨z, hz, v, hv, he, ht⟩
    · exact Or.inr ⟨Complex.conjCLE z, (hbulk z).2 hz, v, hv, he, ht⟩

theorem isCompact_bulk (δ : ℝ) : IsCompact (bulk δ) := by
  refine (isCompact_closedBall (0 : ℂ) (Real.sqrt (max (1 - δ) 0))).of_isClosed_subset
    (isClosed_le (continuous_norm.pow 2) continuous_const) ?_
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  exact Real.le_sqrt_of_sq_le (le_trans hz (le_max_left _ _))

theorem isCompact_unitVectors :
    IsCompact {v : BandVector W ℓ | totalMass v = 1} := by
  refine (isCompact_closedBall (0 : BandVector W ℓ) 1).of_isClosed_subset
    (isClosed_eq continuous_totalMass continuous_const) ?_
  intro v hv
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_le_one_of_totalMass_eq_one hv

/-- Closed eigenpair constraints with compact witnesses give a Borel failure event. -/
theorem measurableSet_rightBad {δ t : ℝ} {observable : BandVector W ℓ → ℝ}
    (ho : Continuous observable) : MeasurableSet (rightBad δ observable t) := by
  let Z := ↥(bulk δ)
  let V := ↥{v : BandVector W ℓ | totalMass v = 1}
  let : CompactSpace Z := isCompact_iff_compactSpace.mp (isCompact_bulk δ)
  let : CompactSpace V := isCompact_iff_compactSpace.mp isCompact_unitVectors
  let closedEvent (n : ℕ) : Set (BandMatrix W ℓ × (Z × V)) :=
    {p | RightEigenpair p.1 p.2.1.val p.2.2.val ∧
      t + 1 / ((n : ℝ) + 1) ≤ observable p.2.2.val}
  have hz : Continuous (fun p : BandMatrix W ℓ × (Z × V) ↦ p.2.1.val) :=
    continuous_subtype_val.comp continuous_snd.fst
  have hv : Continuous (fun p : BandMatrix W ℓ × (Z × V) ↦ p.2.2.val) :=
    continuous_subtype_val.comp continuous_snd.snd
  have hc (n : ℕ) : IsClosed (closedEvent n) :=
    (isClosed_eq (continuous_fst.matrix_mulVec hv) (hz.smul hv)).inter
      (isClosed_le continuous_const (ho.comp hv))
  have he : rightBad δ observable t = ⋃ n, Prod.fst '' closedEvent n := by
    ext A
    rw [Set.mem_iUnion]
    change (∃ z ∈ bulk δ, ∃ v, totalMass v = 1 ∧
      RightEigenpair A z v ∧ t < observable v) ↔ _
    constructor
    · rintro ⟨z, hzb, v, hvu, hpair, hgt⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
      exact ⟨n, ⟨(A, ⟨z, hzb⟩, ⟨v, hvu⟩), ⟨hpair, by linarith⟩, rfl⟩⟩
    · rintro ⟨n, ⟨⟨A', z, v⟩, ⟨hpair, hgap⟩, hA⟩⟩
      change A' = A at hA
      subst A'
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact ⟨z, z.property, v, v.property, hpair, by linarith⟩
  rw [he]
  exact MeasurableSet.iUnion fun n ↦ (isClosedMap_fst_of_compactSpace _ (hc n)).measurableSet

theorem measurableSet_bad {δ t : ℝ} {observable : BandVector W ℓ → ℝ}
    (ho : Continuous observable) : MeasurableSet (bad δ observable t) :=
  (measurableSet_rightBad ho).union
    ((continuous_adjoint W ℓ).measurable (measurableSet_rightBad ho))

/-- A bound for right eigenvectors costs at most a factor two for both sides. -/
theorem measure_bad_le_twice_rightBad {δ t : ℝ} {observable : BandVector W ℓ → ℝ}
    (ho : Continuous observable) :
    matrixLaw W ℓ (bad δ observable t) ≤ 2 * matrixLaw W ℓ (rightBad δ observable t) := by
  have hmap := Measure.map_apply (continuous_adjoint W ℓ).measurable
    (measurableSet_rightBad (δ := δ) (t := t) ho) (μ := matrixLaw W ℓ)
  rw [matrixLaw_map_adjoint] at hmap
  unfold bad
  rw [two_mul]
  calc
    _ ≤ matrixLaw W ℓ (rightBad δ observable t) +
        matrixLaw W ℓ (Matrix.conjTranspose ⁻¹' rightBad δ observable t) :=
      measure_union_le _ _
    _ = _ := by rw [← hmap]

/-- Markov's inequality, followed by adjoint symmetry. The count only needs to
detect violations almost surely, allowing for an exceptional set of matrices. -/
theorem measure_bad_le_twice_expected_count {δ t : ℝ} {observable : BandVector W ℓ → ℝ}
    (ho : Continuous observable) (count : BandMatrix W ℓ → ℝ≥0∞)
    (hc : AEMeasurable count (matrixLaw W ℓ))
    (hcover : ∀ᵐ A ∂matrixLaw W ℓ, A ∈ rightBad δ observable t → 1 ≤ count A) :
    matrixLaw W ℓ (bad δ observable t) ≤ 2 * ∫⁻ A, count A ∂matrixLaw W ℓ := by
  have hmarkov : matrixLaw W ℓ {A | 1 ≤ count A} ≤ ∫⁻ A, count A ∂matrixLaw W ℓ := by
    simpa only [one_mul] using mul_meas_ge_le_lintegral₀ hc 1
  exact (measure_bad_le_twice_rightBad ho).trans
    (mul_le_mul_of_nonneg_left ((measure_mono_ae hcover).trans hmarkov) zero_le)

/-- The maximum relative error of the block masses from 1 / ℓ = W / N.
The norm on the finite product of real coordinates is the supremum norm. -/
noncomputable def relativeBlockError (v : BandVector W ℓ) : ℝ :=
  ‖fun b : Fin ℓ ↦ (ℓ : ℝ) * blockMass v b - 1‖

theorem continuous_relativeBlockError :
    Continuous (relativeBlockError (W := W) (ℓ := ℓ)) := by
  unfold relativeBlockError
  exact (continuous_pi fun b ↦
    (continuous_const.mul (continuous_blockMass b)).sub continuous_const).norm

theorem relativeBlockError_le_iff {v : BandVector W ℓ} {ε : ℝ} (hε : 0 ≤ ε) :
    relativeBlockError v ≤ ε ↔ ∀ b, |(ℓ : ℝ) * blockMass v b - 1| ≤ ε := by
  simpa only [relativeBlockError, Real.norm_eq_abs] using
    (pi_norm_le_iff_of_nonneg (x := fun b : Fin ℓ ↦ (ℓ : ℝ) * blockMass v b - 1) hε)

/-- Along the sequence, the event has probability O(N⁻ᴰ), with an eventual bound. -/
def HasPolynomialTail (W L : ℕ → ℕ) (D : ℝ)
    (events : (n : ℕ) → Set (BandMatrix (W n) (L n))) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
    matrixLaw (W n) (L n) (events n) ≤
      ENNReal.ofReal (C * ((W n * L n : ℕ) : ℝ) ^ (-D))

/-- Statement of Theorem 1.1. The two limits use the actual dimension N = Wℓ.
Fixed positive tolerances express the uniform vanishing errors in the paper. -/
def Theorem1_1 : Prop :=
  ∀ (W L : ℕ → ℕ) (δ D : ℝ),
    (∀ n, 1 ≤ W n) → (∀ n, 4 ≤ L n) →
    Tendsto (fun n ↦ W n * L n) atTop atTop →
    0 < δ → δ < 1 → 0 < D →
    (Tendsto (fun n ↦ (W n : ℝ) / Real.sqrt ((W n * L n : ℕ) : ℝ)) atTop atTop →
      ∀ ε : ℝ, 0 < ε → HasPolynomialTail W L D (fun n ↦
        bad δ norm (((W n * L n : ℕ) : ℝ) ^ (-(1 / 2 : ℝ) + ε)))) ∧
    (Tendsto (fun n ↦ (W n : ℝ) ^ 2 /
      (((W n * L n : ℕ) : ℝ) * Real.log ((W n * L n : ℕ) : ℝ))) atTop atTop →
      ∀ ε : ℝ, 0 < ε → HasPolynomialTail W L D (fun n ↦
        bad δ (fun v ↦ max
          (‖v‖ - (((W n * L n : ℕ) : ℝ) ^ (-(1 / 2 : ℝ) + ε)))
          (relativeBlockError v - ε)) 0))

end NHBandPoisson
