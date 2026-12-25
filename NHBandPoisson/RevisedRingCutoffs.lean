module

public import NHBandPoisson.RevisedRingJoint

/-! Domination by the uncut determinant for arbitrary table cutoffs,
including the enlarged sharp window used by the switching estimates. -/

@[expose] public noncomputable section

open MeasureTheory
open NHBandPoisson.RevisedOpen
open scoped ENNReal Fin.NatCast Fin.CommRing

namespace NHBandPoisson.RevisedRing

variable {n W : ℕ} [NeZero n] {z : ℂ} {T η : ℝ} {ω : Position n}

def smoothMask (W : ℕ) (z : ℂ) (T η : ℝ) : Table (Fin n) → ℝ :=
  cutoff Adjacent (windowWidth η) (W*(1-‖z‖^2)/3) (innerRadius W T η)

def plusMask (W : ℕ) (z : ℂ) (T η : ℝ) : Table (Fin n) → ℝ :=
  sharp Adjacent (W*(1-‖z‖^2)/3) (fun i ↦ outer (windowWidth η) (innerRadius W T η) i+1)

def innerMask (W : ℕ) (z : ℂ) (T η : ℝ) : Table (Fin n) → ℝ :=
  sharp Adjacent (W*(1-‖z‖^2)/3) (innerRadius W T η)

def observed (W : ℕ) (z : ℂ) (χ : Table (Fin n) → ℝ) (ω : Position n) :=
  (sample W z χ ω).intensity + (sample W z χ ω).mark

theorem measurable_good (W : ℕ) (z : ℂ) (T η : ℝ) :
    MeasurableSet {ω : Position n | good W z T η ω} := by
  simp only [good,Set.ofPred_forall,Set.ofPred_and]
  apply MeasurableSet.iInter
  intro i
  exact (measurableSet_lt measurable_const (by fun_prop)).inter
    ((measurableSet_le (by fun_prop) measurable_const).inter
      (measurableSet_le (by fun_prop) measurable_const))

omit [NeZero n] in
theorem mask_bounds (hη : 0 < η) (B : Table (Fin n)) :
    0 ≤ innerMask W z T η B ∧ innerMask W z T η B ≤ smoothMask W z T η B ∧
    smoothMask W z T η B ≤ 1 ∧ 0 ≤ plusMask W z T η B ∧ plusMask W z T η B ≤ 1 := by
  have h₀ := windowWidth_pos hη
  refine ⟨sharp_nonneg _ _ _ _,?_,(cutoff_unit h₀ _).2,sharp_nonneg _ _ _ _,?_⟩
  · rw [innerMask,sharp]
    split
    · next h => rw [smoothMask,cutoff_one h₀ h]
    · exact (cutoff_unit h₀ _).1
  · rw [plusMask,sharp]
    split <;> norm_num

theorem markPlus_eq (W : ℕ) (z : ℂ) (T η : ℝ) (ω : Position n) :
    markPlus W z T η ω = (sample W z (plusMask W z T η) ω).mark := by
  unfold Profile.mark Profile.smooth sample
  dsimp only
  rw [plusMask,functional_sharp]
  rfl

theorem mask_mono (hn : 1 < n) (hm : ∀ i, 0 < ω.1 i)
    {χ ψ : Table (Fin n) → ℝ} (hχ : ∀ B, χ B ≤ ψ B) :
    (sample W z χ ω).intensity ≤ (sample W z ψ ω).intensity ∧
    (sample W z χ ω).mark ≤ (sample W z ψ ω).mark := by
  let f := sample W z χ ω
  exact ⟨functional_mono_cutoff (P := Adjacent) (a:=f.a) (t:=fun i ↦ f.a i - 1) hχ
      (Profile.spectralPoly_nonneg (f:=f) hn hm (sq_nonneg _)),
    functional_mono_cutoff (P := Adjacent) (a:=f.a) (t:=fun i ↦ f.a i - 1) hχ
      (Profile.markPoly_nonneg (f:=f) hn hm (sq_nonneg _))⟩

theorem mask_nonneg (hn : 1 < n) (hm : ∀ i, 0 < ω.1 i)
    {χ : Table (Fin n) → ℝ} (hχ : ∀ B, 0 ≤ χ B) :
    0 ≤ (sample W z χ ω).intensity ∧ 0 ≤ (sample W z χ ω).mark := by
  let f := sample W z χ ω
  exact ⟨functional_nonneg (P := Adjacent) (a:=f.a) (t:=fun i ↦ f.a i - 1) hχ
      (Profile.spectralPoly_nonneg (f:=f) hn hm (sq_nonneg _)),
    functional_nonneg (P := Adjacent) (a:=f.a) (t:=fun i ↦ f.a i - 1) hχ
      (Profile.markPoly_nonneg (f:=f) hn hm (sq_nonneg _))⟩

/-- Keep both determinants intact when discarding an exceptional
configuration. On retained masses and counts, only exceptional tables
contribute. -/
def exceptional (W : ℕ) (z : ℂ) (T η : ℝ) (ω : Position n) : ℝ :=
  observed W z 1 ω -
    {u : Position n | good W z T η u}.indicator (observed W z (innerMask W z T η)) ω

theorem cutoff_loss (hn : 1 < n) (hm : ∀ i, 0 < ω.1 i) (hη : 0 < η) :
    let S := {u : Position n | good W z T η u}
    |fullIntensity W z ω - S.indicator (intensity W z T η) ω| ≤ exceptional W z T η ω ∧
    |fullMark W z ω - S.indicator (mark W z T η) ω| ≤ exceptional W z T η ω := by
  intro S
  have hu := mask_nonneg (W:=W) (z:=z) (χ:=1) hn hm (fun _ ↦ zero_le_one)
  unfold exceptional observed
  by_cases hg : ω ∈ S
  · rw [Set.indicator_of_mem hg,Set.indicator_of_mem hg,Set.indicator_of_mem hg]
    have h₀ := mask_mono (W:=W) (z:=z) hn hm (fun B ↦ (mask_bounds (W:=W) (z:=z) (T:=T) hη B).2.1)
    have h₁ := mask_mono (W:=W) (z:=z) (ψ:=1) hn hm
      (fun B ↦ (mask_bounds (W:=W) (z:=z) (T:=T) hη B).2.2.1)
    change |(sample W z 1 ω).intensity - (sample W z (smoothMask W z T η) ω).intensity| ≤ _ ∧
      |(sample W z 1 ω).mark - (sample W z (smoothMask W z T η) ω).mark| ≤ _
    rw [abs_of_nonneg (sub_nonneg.mpr h₁.1),abs_of_nonneg (sub_nonneg.mpr h₁.2)]
    constructor <;> linarith only [h₀.1,h₀.2,h₁.1,h₁.2]
  · rw [Set.indicator_of_notMem hg,Set.indicator_of_notMem hg,Set.indicator_of_notMem hg,
      sub_zero,sub_zero,sub_zero]
    change |(sample W z 1 ω).intensity| ≤ _ ∧ |(sample W z 1 ω).mark| ≤ _
    rw [abs_of_nonneg hu.1,abs_of_nonneg hu.2]
    exact ⟨le_add_of_nonneg_right hu.2,le_add_of_nonneg_left hu.1⟩

end NHBandPoisson.RevisedRing
