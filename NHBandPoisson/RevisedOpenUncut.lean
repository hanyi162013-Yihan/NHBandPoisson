module

public import NHBandPoisson.RevisedOpenCountMeasure

/-! A single table functional handles the spectral insertion and all
separate block insertions. It can be used without a cutoff, with the
smooth cutoff, and on the discarded set. -/

@[expose] public noncomputable section

open MeasureTheory Finset MvPolynomial
open NHBandPoisson.RevisedRing NHBandPoisson.ColumnPoly

namespace NHBandPoisson.RevisedOpen

variable {W M n : ℕ} {A : Finset (Fin (n+1))} {R : Fin (n+1) → ℝ}

abbrev Insertion (n : ℕ) := Option (Fin (n+1))

def raw (W : ℕ) (ω : Position n) : Fiber n :=
  physical W (fun _ _ ↦ 1) (fun _ ↦ 0) ω

def poly (W : ℕ) (A : Finset (Fin (n+1))) (j : Insertion n) (ω : Position n) :=
  match j with
  | none => (raw W ω).spectralPoly A
  | some i => (raw W ω).markedPoly i

def weighted (W : ℕ) (A : Finset (Fin (n+1))) (j : Insertion n)
    (χ : Position n → Table (Fin (n+1)) → ℝ) (ω : Position n) :=
  let a := (raw W ω).a
  functional OpenAdjacent a (fun b ↦ a b-1) (χ ω) (poly W A j ω)

def uncut (W : ℕ) (A : Finset (Fin (n+1))) (j : Insertion n) :=
  weighted W A j (fun _ _ ↦ 1)

def smoothed (W M : ℕ) (A : Finset (Fin (n+1))) (R : Fin (n+1) → ℝ) (j : Insertion n) :=
  weighted W A j (fun ω ↦ (sample W M R ω).χ)

def observable (k : ℕ) (A : Finset (Fin (n+1))) (j : Insertion n) :=
  match j with
  | none => spectralFunction k A
  | some i => markedFunction k i

theorem poly_nonneg (j : Insertion n) {ω : Position n} (hμ : ∀ i,0<ω.2.1 i) :
    Nonneg (poly W A j ω) := by
  have h : Model (raw W ω) := physical_model hμ
  cases j with
  | none => exact h.spectral_nonneg A
  | some i => exact h.marked_nonneg i

theorem uncut_nonneg (j : Insertion n) (ω : Position n) (hμ : ∀ i,0<ω.2.1 i) :
    0≤uncut W A j ω :=
  functional_nonneg (fun _ ↦ zero_le_one) (poly_nonneg j hμ)

theorem measurable_poly (j : Insertion n) : MeasPoly (poly W A j) := by
  cases j with
  | some i =>
    change MeasPoly (fun ω ↦ weightedVar (sample W 0 (fun _ ↦ 0) ω).S i *
      (sample W 0 (fun _ ↦ 0) ω).matrix.det)
    exact (sample_weight _).mul (MeasPoly.det sample_matrix)
  | none =>
    change MeasPoly (fun ω ↦ (sample W 0 (fun _ ↦ 0) ω).spectralPoly A)
    simp only [Fiber.spectralPoly,det_spectralPencil,border_mark,quadraticAdj]
    apply MeasPoly.sub
    · apply MeasPoly.sum
      intro i _
      exact (MeasPoly.scalar (measurable_sample_b _)).mul
        ((sample_weight _).mul (MeasPoly.det sample_matrix))
    · apply MeasPoly.mul (MeasPoly.scalar measurable_sample_q)
      apply MeasPoly.sum
      intro i _
      apply MeasPoly.sum
      intro j _
      exact ((sample_mixed A i).mul (sample_mixed A j)).mul (MeasPoly.adj sample_matrix i j)

theorem measurable_weighted (j : Insertion n) {χ : Position n → Table (Fin (n+1)) → ℝ}
    (hχ : ∀ B,Measurable (fun ω ↦ χ ω B)) :
    Measurable (weighted W A j χ) := by
  have ha : Measurable (fun ω : Position n ↦ (raw W ω).a) :=
    measurable_sample_a (W:=W) (M:=0) (R:=fun _ ↦ 0)
  have ht : Measurable (fun ω : Position n ↦ fun i ↦ (raw W ω).a i-1) :=
    (measurable_of_countable (fun a : Fin (n+1) → ℕ ↦ fun i ↦ a i-1)).comp ha
  exact measurable_functional OpenAdjacent ha ht hχ (measurable_poly j)

theorem measurable_uncut (j : Insertion n) : Measurable (uncut W A j) :=
  measurable_weighted j fun _ ↦ measurable_const

theorem measurable_smoothed (j : Insertion n) : Measurable (smoothed W M A R j) :=
  measurable_weighted _ measurable_sample_χ

theorem measurable_sharp (B : Table (Fin (n+1))) :
    Measurable (fun ω : Position n ↦ sharp OpenAdjacent (raw W ω).m R B) := by
  unfold sharp
  have hs : MeasurableSet {ω : Position n | ∀ i j, OpenAdjacent i j → |(B i j:ℝ)-(raw W ω).m| ≤ R j} := by
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro j
    by_cases h : OpenAdjacent i j
    · simp only [h,true_implies]
      apply measurableSet_le _ measurable_const
      simp only [raw,physical,Fiber.m]
      fun_prop
    · simp [h]
  classical
  convert ((measurable_const (a:=(1:ℝ))).indicator hs) using 1
  funext ω
  simp [Set.indicator_apply]

theorem measurable_plus (i : Fin (n+1)) :
    Measurable (fun ω ↦ (sample W M R ω).markPlus i) := by
  have h := measurable_weighted (W:=W) (A:=∅) (some i)
    (χ:=fun ω ↦ sharp OpenAdjacent (raw W ω).m (outer M R)) measurable_sharp
  unfold weighted at h
  simp only [functional_sharp] at h
  exact h

end NHBandPoisson.RevisedOpen
