module

public import NHBandPoisson.OpenResolventFractionalDisk
public import NHBandPoisson.PathPartitionIntervals
public import NHBandPoisson.SimultaneousEigenvectorEnvelopes

/-! A bounded number of cut paths satisfy a common polynomial
threshold for their resolvent area integrals. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {W L : ℕ}

theorem openResolventArea_bad_measureReal_le {δ p C : ℝ} (hδ : 0≤δ) (hC : 0≤C)
    (hW : 0<W) (hL : 0<L) {U : Set ℂ} (hU : U⊆bulk δ) (hUm : MeasurableSet U)
    (ℓ : ℕ) (hℓ : ℓ≤L)
    (hMoment : ∀ z∈bulk δ,
      (∫⁻ A : BandMatrix W ℓ,squareMassPower p (shiftedBandMatrix A z)⁻¹ ∂openMatrixLaw W ℓ)≤
        ENNReal.ofReal (C*((W*ℓ:ℕ):ℝ)^17)) :
    (openMatrixLaw W ℓ).real {A | ENNReal.ofReal (((W*L:ℕ):ℝ)^19)<openResolventArea p U A}≤
      C*Real.pi/((W*L:ℕ):ℝ)^2 := by
  let N : ℝ := ((W*L:ℕ):ℝ)
  let t := ENNReal.ofReal (N^19)
  let A := {B : BandMatrix W ℓ | t<openResolventArea p U B}
  let μ := openMatrixLaw W ℓ
  have hN : 0<N := by
    change (0:ℝ)<((W*L:ℕ):ℝ)
    exact_mod_cast Nat.mul_pos hW hL
  have hSize : ((W*ℓ:ℕ):ℝ)≤N := by
    change ((W*ℓ:ℕ):ℝ)≤((W*L:ℕ):ℝ)
    exact_mod_cast Nat.mul_le_mul_left W hℓ
  have hTail : t*μ A≤ENNReal.ofReal (C*Real.pi*N^17) := by
    refine (openResolventArea_bad_le hU hUm t hMoment).trans ?_
    calc
      _≤ENNReal.ofReal (C*N^17)*ENNReal.ofReal Real.pi := by
        apply mul_le_mul'
        · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Nat.cast_nonneg _) hSize 17) hC)
        · exact (measure_mono hU).trans (volume_bulk_le_pi hδ)
      _=_ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hTail
  rw [ENNReal.toReal_mul,show t.toReal=N^19 from ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)] at hReal
  change (μ A).toReal≤C*Real.pi/N^2
  apply (le_div_iff₀ (sq_pos_of_pos hN)).mpr
  calc
    _=(N^19*(μ A).toReal)/N^17 := by field_simp
    _≤(C*Real.pi*N^17)/N^17 := div_le_div_of_nonneg_right hReal (by positivity)
    _=_ := by field_simp

theorem measureReal_periodicLeafResolventArea_bad_le (P : OpenPathPartition L)
    {δ p C : ℝ} (hδ : 0≤δ) (hC : 0≤C) (hW : 0<W) (hL : 0<L)
    {U : Set ℂ} (hU : U⊆bulk δ) (hUm : MeasurableSet U)
    (hMoment : ∀ ℓ : ℕ,∀ z∈bulk δ,
      (∫⁻ A : BandMatrix W ℓ,squareMassPower p (shiftedBandMatrix A z)⁻¹ ∂openMatrixLaw W ℓ)≤
        ENNReal.ofReal (C*((W*ℓ:ℕ):ℝ)^17)) :
    (matrixLaw W L).real {A | ∃ i : P.Leaf,
      ENNReal.ofReal (((W*L:ℕ):ℝ)^19)<openResolventArea p U (P.leafMatrix (cutPeriodicWrap A) i)}≤
      (Fintype.card P.Leaf:ℝ)*(C*Real.pi/((W*L:ℕ):ℝ)^2) := by
  let t := ENNReal.ofReal (((W*L:ℕ):ℝ)^19)
  let S (i : P.Leaf) : Set (BandMatrix W (P.leafLength i)) := {A | t<openResolventArea p U A}
  let F (i : P.Leaf) (A : BandMatrix W L) := P.leafMatrix (cutPeriodicWrap A) i
  have hEvt : {A : BandMatrix W L | ∃ i : P.Leaf,t<openResolventArea p U (F i A)}=
      ⋃ i : P.Leaf,F i ⁻¹' S i := by ext A; simp [S]
  change (matrixLaw W L).real _≤_
  rw [hEvt]
  refine (measureReal_iUnion_fintype_le (fun i ↦ F i ⁻¹' S i)).trans ?_
  calc
    _≤∑ _i : P.Leaf,(C*Real.pi/((W*L:ℕ):ℝ)^2) := by
      apply Finset.sum_le_sum
      intro i _
      have hM : MeasurePreserving (F i) (matrixLaw W L) (openMatrixLaw W (P.leafLength i)) :=
        (measurePreserving_eval (μ:=fun j ↦ openMatrixLaw W (P.leafLength j)) i).comp
          (P.measurePreserving_ringLeafMatrix W)
      have hSm : MeasurableSet (S i) := measurableSet_lt measurable_const (measurable_openResolventArea p U)
      rw [measureReal_def,hM.measure_preimage hSm.nullMeasurableSet]
      exact openResolventArea_bad_measureReal_le hδ hC hW hL hU hUm _
        ((Nat.le_add_left _ _).trans (P.leafStart_add_leafLength_le i)) (hMoment _)
    _=_ := by simp [nsmul_eq_mul]

end NHBandPoisson
