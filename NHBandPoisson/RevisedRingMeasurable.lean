module

public import NHBandPoisson.RevisedRingIntegral
public import NHBandPoisson.RevisedRingObservable
public import NHBandPoisson.RevisedOpenMeasurable

/-! The two insertions are measurable functions of the mass and forced
count vector, for any fixed transverse cutoff. -/

@[expose] public noncomputable section

open Matrix MeasureTheory MvPolynomial Finset
open NHBandPoisson.RevisedOpen
open scoped Fin.NatCast Fin.CommRing

namespace NHBandPoisson.RevisedRing

variable {n : ℕ} [NeZero n] (W : ℕ) (z : ℂ) (χ : Table (Fin n) → ℝ)

def sample (ω : Position n) : Profile W n := ⟨ω.1, ω.2, ‖z‖^2, χ, fun _ ↦ 0⟩

def fullIntensity (W : ℕ) (z : ℂ) (ω : Position n) := (sample W z (fun _ ↦ 1) ω).intensity
def fullMark (W : ℕ) (z : ℂ) (ω : Position n) := (sample W z (fun _ ↦ 1) ω).mark

theorem meas_S (k : Fin n) : Measurable fun ω ↦ (sample W z χ ω).S k := by
  simp only [Profile.S,sample]
  fun_prop

theorem meas_b (k : Fin n) : Measurable fun ω ↦ (sample W z χ ω).b k := by
  have h : Measurable fun ω : Position n ↦ ((W - ω.2 k : ℕ):ℝ) :=
    (measurable_of_countable (fun m : ℕ ↦ ((W-m : ℕ):ℝ))).comp ((measurable_pi_apply k).comp measurable_snd)
  exact (measurable_const.mul (((measurable_pi_apply _).comp measurable_fst).div
    (meas_S W z χ k))).div (h.div_const _)

theorem meas_entry (k i j : Fin n) :
    Measurable fun ω ↦ entry ((sample W z χ ω).blocks k) k i j := by
  have hp : Measurable fun ω ↦ (sample W z χ ω).p k :=
    ((measurable_pi_apply _).comp measurable_fst).div (meas_S W z χ k)
  have hs : Measurable fun ω ↦ (sample W z χ ω).s k :=
    ((measurable_pi_apply _).comp measurable_fst).div (meas_S W z χ k)
  have hq : Measurable fun ω ↦ (sample W z χ ω).q := measurable_const
  have hb := meas_b W z χ k
  simp only [Profile.blocks,entry,edgeBlock]
  split_ifs <;> fun_prop

theorem meas_localMixed (k i : Fin n) :
    Measurable fun ω ↦ (sample W z χ ω).localMixed k i := by
  have hm (j) : Measurable fun ω ↦ (sample W z χ ω).μ j :=
    (measurable_pi_apply _).comp measurable_fst
  have hb := meas_b W z χ k
  simp only [Profile.localMixed]
  fun_prop

theorem meas_ambient (k : Fin n) {d : Position n → ℝ} (hd : Measurable d) (w : ℝ)
    (i j : Fin (n+1)) : Measurable fun ω ↦ (sample W z χ ω).ambient (d ω) w k i j := by
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [Profile.ambient,border,Matrix.of_apply,Fin.cons_zero,Fin.cons_succ]
  · exact (meas_S _ _ _ _).mul hd
  · exact measurable_const.mul (meas_localMixed _ _ _ _ _)
  · exact measurable_const.mul (meas_localMixed _ _ _ _ _)
  · exact (meas_S _ _ _ _).mul (meas_entry _ _ _ _ _ _)

theorem meas_restrict {M : Position n → Square ℝ (n+1)}
    (h : ∀ i j, Measurable fun ω ↦ M ω i j) (i j : Fin n) :
    Measurable fun ω ↦ restrictEdges (M ω) i j := by
  simp only [restrictEdges,compress,Matrix.submatrix_apply,Matrix.mul_apply]
  apply Finset.measurable_fun_sum
  intro k _
  apply Measurable.mul _ measurable_const
  apply Finset.measurable_fun_sum
  exact fun _ _ ↦ measurable_const.mul (h _ _)

omit [NeZero n] in
theorem meas_linear_det {A : Position n → Fin n → Square ℝ n}
    (h : ∀ k i j, Measurable fun ω ↦ A ω k i j) :
    MeasPoly (fun ω ↦ (linearPencil (A ω)).det) := by
  apply MeasPoly.det
  intro i j
  simp only [linearPencil,Matrix.of_apply]
  apply MeasPoly.sum
  exact fun _ _ ↦ (MeasPoly.scalar (h _ _ _)).mul (MeasPoly.const _)

omit [NeZero n] in
theorem meas_smooth {p : Position n → MvPolynomial (Fin n) ℝ} (hp : MeasPoly p) :
    Measurable fun ω ↦ (sample W z χ ω).smooth (p ω) := by
  have ha : Measurable fun ω ↦ (sample W z χ ω).a :=
    (measurable_of_countable (fun l : Fin n → ℕ ↦ fun i ↦ W - l i)).comp measurable_snd
  have ht : Measurable fun ω i ↦ (sample W z χ ω).a i-1 :=
    (measurable_of_countable (fun l : Fin n → ℕ ↦ fun i ↦ l i-1)).comp ha
  exact measurable_functional Adjacent ha ht (χ := fun _ ↦ χ) (fun _ ↦ measurable_const) hp

theorem meas_intensity : Measurable (fun ω ↦ (sample W z χ ω).intensity) := by
  apply meas_smooth
  change MeasPoly fun ω ↦ (sample W z χ ω).spectralPoly
  have he (ω : Position n) := (sample W z χ ω).spectralPoly_eq (sq_nonneg ‖z‖)
  simp_rw [← he]
  apply meas_linear_det
  intro k
  exact meas_restrict (meas_ambient W z χ k (meas_b W z χ k) (Real.sqrt (‖z‖^2)))

theorem meas_mark : Measurable (fun ω ↦ (sample W z χ ω).mark) := by
  apply meas_smooth
  change MeasPoly fun ω ↦ (sample W z χ ω).markPoly
  simp_rw [← Profile.markPoly_eq]
  apply meas_linear_det
  intro k
  exact meas_restrict (meas_ambient W z χ k (measurable_const (a := 1)) 0)

end NHBandPoisson.RevisedRing
