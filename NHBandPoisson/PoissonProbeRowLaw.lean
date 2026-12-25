module

public import NHBandPoisson.PoissonProbeMultipleHit
public import NHBandPoisson.BandMatrixPencil

/-! The free replacement Gaussian row in Section 7.2. Its entries have the
original matrix variance. The pole count is averaged over that row. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal Matrix NNReal

namespace NHBandPoisson

variable {W n : ℕ}

abbrev poissonProbeRowLaw (i : Site W n) :=
  Measure.pi (fun _ : OpenRowColumns i ↦ entryLaw W)

def poissonProbeRow (i : Site W n) (x : OpenRowColumns i → ℂ) :=
  embeddedGaussianRow (Function.Embedding.subtype (fun k : Site W n ↦ OpenAdjacent i.1 k.1)) x

theorem continuous_poissonProbeRow (i : Site W n) : Continuous (poissonProbeRow i) := by
  unfold poissonProbeRow embeddedGaussianRow
  exact continuous_finsetSum _ fun j _ ↦ (continuous_apply j).smul continuous_const

theorem poissonProbeRow_supported (i : Site W n) (x : OpenRowColumns i → ℂ)
    (j : Site W n) (hj : ¬OpenAdjacent i.1 j.1) : poissonProbeRow i x j = 0 := by
  unfold poissonProbeRow embeddedGaussianRow
  rw [Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro k _
  have h : j ≠ k.val := by rintro rfl; exact hj k.property
  simp [h]

theorem poissonProbeRow_update_spectral_slice (i : Site W n)
    (y : BoxRowExterior (fun p ↦ OpenAdjacent p.1.1 p.2.1) i → ℂ)
    (x b : OpenRowColumns i → ℂ) :
    let P : BoxEntrySupport W n := fun p ↦ OpenAdjacent p.1.1 p.2.1
    (assembleSplitBoxRow P i (y,x)).updateRow i (poissonProbeRow i b) =
      assembleSplitBoxRow P i (y,b) := by
  intro P
  ext j k
  by_cases hj : j = i
  · subst j
    have hEntry (l : OpenRowColumns i) : Matrix.single i l.val (b l) i k =
        b l * (Pi.single l.val 1 : BandVector W n) k := by
      by_cases hk : k = l.val <;> simp [hk, eq_comm]
    have hzero : assembleBoxRowExterior P i y i k = 0 := by simp [assembleBoxRowExterior]
    simp only [Matrix.updateRow_self,poissonProbeRow,embeddedGaussianRow,Pi.smul_apply,
      Finset.sum_apply,smul_eq_mul,assembleSplitBoxRow,addGaussianRow,Matrix.add_apply,hzero,
      zero_add,Matrix.sum_apply,Function.Embedding.subtype_apply,hEntry]
    rfl
  · rw [Matrix.updateRow_ne hj]
    unfold assembleSplitBoxRow
    rw [addGaussianRow_off_pin _ _ _ _ hj,addGaussianRow_off_pin _ _ _ _ hj]

def poissonPoleCount (i : Site W n) (ρ : ℝ) (q : ℂ × BandMatrix W n) :=
  ∫⁻ b, ENNReal.ofReal (eigenvalueCountIn (q.2.updateRow i (poissonProbeRow i b))
    (ball q.1 ρ) : ℝ) ∂poissonProbeRowLaw i

theorem measurable_poissonPoleCount (i : Site W n) (ρ : ℝ) :
    Measurable (poissonPoleCount i ρ) := by
  let X := (ℂ × BandMatrix W n) × (OpenRowColumns i → ℂ)
  let B (p : X) := p.1.2.updateRow i (poissonProbeRow i p.2)
  have hB : Continuous B := Continuous.matrix_updateRow i
    continuous_fst.snd ((continuous_poissonProbeRow i).comp continuous_snd)
  have h : Measurable (fun p : X ↦ (eigenvalueCountIn (B p) (ball p.1.1 ρ) : ℝ)) := by
    simp_rw [eigenvalueCountIn_cast_eq_sum]
    apply Finset.measurable_fun_sum
    intro j _
    have he : Measurable (fun p : X ↦ orderedEigenvalues (B p) j) :=
      (measurable_orderedEigenvalues.eval (a:=j)).comp hB.measurable
    change Measurable (fun p : X ↦ (ball p.1.1 ρ).indicator (fun _ ↦ (1:ℝ)) (orderedEigenvalues (B p) j))
    have hset : MeasurableSet {p : X | orderedEigenvalues (B p) j ∈ ball p.1.1 ρ} :=
      measurableSet_lt (he.dist measurable_fst.fst) measurable_const
    convert (measurable_const (a := (1:ℝ))).indicator hset using 1
    funext p
    by_cases hp : orderedEigenvalues (B p) j ∈ ball p.1.1 ρ
    · rw [indicator_of_mem hp, indicator_of_mem (show p ∈ {q : X | orderedEigenvalues (B q) j ∈ ball q.1.1 ρ} from hp)]
    · rw [indicator_of_notMem hp, indicator_of_notMem (show p ∉ {q : X | orderedEigenvalues (B q) j ∈ ball q.1.1 ρ} from hp)]
  exact (ENNReal.measurable_ofReal.comp h).lintegral_prod_right' (ν := poissonProbeRowLaw i)

theorem poissonPoleCount_zero_iff (Y : BandMatrix W n) (z : ℂ) (ρ : ℝ) :
    eigenvalueCountIn Y (ball z ρ) = 0 ↔ ∀ u ∈ ball z ρ, Y.charpoly.eval u ≠ 0 := by
  classical
  constructor
  · intro h u hu he
    have hm : u ∈ Y.charpoly.roots := (Polynomial.mem_roots (Matrix.charpoly_monic Y).ne_zero).mpr he
    obtain ⟨j,rfl⟩ := (mem_roots_iff_exists_orderedEigenvalues Y u).mp hm
    have hj : j ∈ Finset.univ.filter (fun k ↦ orderedEigenvalues Y k ∈ ball z ρ) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩
    exact (Finset.card_pos.mpr ⟨j,hj⟩).ne' h
  · intro h
    unfold eigenvalueCountIn
    rw [Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
    exact fun j hj ↦ h _ (Finset.mem_filter.mp hj).2 (orderedEigenvalues_isRoot Y j)

end NHBandPoisson
