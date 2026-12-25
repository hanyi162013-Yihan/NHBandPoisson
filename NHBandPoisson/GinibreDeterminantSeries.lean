module

public import NHBandPoisson.GinibreCountingAndreief
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! An absolutely convergent series in each column can be expanded
inside a determinant. The resulting product series is absolutely convergent. -/

@[expose] public noncomputable section

open MeasureTheory Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {A : Type*} [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A] {k : ℕ}
local notation "F" => Fin k

set_option maxHeartbeats 800000 in
theorem det_ginibreMatrixOfColumnSeries (f : F → F → A → ℂ)
    (hf : ∀ i j, Summable (fun a ↦ ‖f i j a‖)) :
    Summable (fun a : F → A ↦ ‖(Matrix.of fun i j ↦ f i j (a j)).det‖) ∧
    (Matrix.of fun i j ↦ ∑' a, f i j a).det =
      ∑' a : F → A, (Matrix.of fun i j ↦ f i j (a j)).det := by
  classical
  let C : Measure A := Measure.count
  let μ : Measure (F → A) := Measure.pi fun _ : F ↦ C
  have hCount : μ = Measure.count := ginibreCount_pi_eq_count k
  let P := Equiv.Perm F
  let sign (p : P) : ℂ := (↑(Equiv.Perm.sign p : ℤˣ) : ℤ)
  let G (p : P) (a : F → A) : ℂ := sign p * ∏ j : F, f (p j) j (a j)
  let B (a : F → A) := (Matrix.of fun i j ↦ f i j (a j)).det
  have hB (a : F → A) : B a = ∑ p : P, G p a := by
    unfold B
    rw [Matrix.det_apply']
    rfl
  have hG (p : P) : Integrable (G p) μ :=
    (Integrable.fin_nat_prod
      (f:=fun j a ↦ f (p j) j a) (μ:=fun _ : F ↦ C)
      (fun j ↦ integrable_count_iff.mpr (hf (p j) j))).const_mul _
  have hInt : Integrable B μ := by
    rw [funext hB]
    exact integrable_finsetSum _ (fun p _ ↦ hG p)
  refine ⟨integrable_count_iff.mp (hCount ▸ hInt),?_⟩
  have hSum (p : P) : Summable (G p) :=
    (integrable_count_iff.mp (hCount ▸ hG p)).of_norm
  have hIntegral (p : P) : ∑' a : F → A, G p a =
      sign p * ∏ j : F, ∑' a : A, f (p j) j a := by
    have h := integral_countable (hCount ▸ hG p)
    simp only [measureReal_def,Measure.count_singleton,ENNReal.toReal_one,one_smul] at h
    rw [← h,← hCount]
    unfold G μ
    rw [integral_const_mul,integral_fin_nat_prod_eq_prod
      (μ:=fun _ : F ↦ C) (fun j a ↦ f (p j) j a)]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    have he := integral_countable (integrable_count_iff.mpr (hf (p j) j))
    simpa only [C,measureReal_def,Measure.count_singleton,ENNReal.toReal_one,one_smul] using he
  change _ = ∑' a : F → A, B a
  simp_rw [hB]
  rw [Summable.tsum_finsetSum (s:=Finset.univ) (fun p _ ↦ hSum p),Matrix.det_apply']
  simp_rw [hIntegral]
  rfl

end NHBandPoisson
