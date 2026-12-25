module

public import NHBandPoisson.RevisedOpenMeasurable

/-! Measurability of the path spectral column and marked row summands
in the original mass, count and spectral variables. -/

@[expose] public noncomputable section

open Finset MeasureTheory MvPolynomial
open NHBandPoisson.RevisedRing

namespace NHBandPoisson.RevisedOpen

variable {n W M : ℕ} {R : Fin (n+1) → ℝ}

theorem measurable_smooth {f : ℝ → ℝ} (hf : Measurable f) (M : ℕ) :
    Measurable (smooth M f) := by
  unfold smooth
  fun_prop

theorem measurable_window (M : ℕ) (r : ℝ) : Measurable (window M r) := by
  apply measurable_smooth
  apply measurable_smooth
  unfold indicator
  apply Measurable.ite _ measurable_const measurable_const
  exact measurableSet_le (by fun_prop) measurable_const

theorem measurable_sample_χ (B : Table (Fin (n+1))) :
    Measurable (fun ω ↦ (sample W M R ω).χ B) := by
  simp only [sample,physical,windowFamily,cutoff,productWindow]
  apply Finset.measurable_fun_prod
  intro i _
  exact (measurable_window _ _).comp (by fun_prop)

theorem measurable_sample_a : Measurable (fun ω ↦ (sample W M R ω).a) := by
  apply Measurable.of_eval
  intro i
  exact (measurable_of_countable (fun k : ℕ ↦ W-k)).comp
    ((measurable_pi_apply i).comp measurable_snd.snd)

theorem measurable_sample_q : Measurable (fun ω ↦ (sample W M R ω).q) :=
  measurable_fst.norm.pow_const 2

theorem measurable_sample_S (i : Fin (n+1)) : Measurable (fun ω ↦ (sample W M R ω).S i) := by
  simp only [sample,physical,openPathMassNeighborhood]
  fun_prop

theorem measurable_share (i : Fin (n+1)) (j : Fin 3) :
    Measurable (fun ω : Position n ↦ openPathMaskedShare (openPathMassLogIncrements ω.2.1) i j) := by
  have hl (g : Fin n → Fin (n+1)) :
      Measurable (fun ω : Position n ↦ openPathIncidentLog g (openPathMassLogIncrements ω.2.1) i) := by
    simp only [openPathIncidentLog,openPathMassLogIncrements]
    fun_prop
  have hs (k : Fin 3) : Measurable (fun ω : Position n ↦
      maskedShareNumerator (openPathSlots i)
        (openPathIncidentLog Fin.succ (openPathMassLogIncrements ω.2.1) i)
        (openPathIncidentLog Fin.castSucc (openPathMassLogIncrements ω.2.1) i) k) := by
    unfold maskedShareNumerator shareNumerator
    split_ifs <;> first | exact measurable_const | exact (hl _).neg.exp | exact (hl _).exp
  exact (hs j).div (measurable_fun_sum univ (fun k _ ↦ hs k))

theorem measurable_sample_b (i : Fin (n+1)) : Measurable (fun ω ↦ (sample W M R ω).b i) := by
  have ha := (measurable_pi_apply i).comp (measurable_sample_a (W := W) (M := M) (R := R))
  exact (measurable_const.mul (measurable_share i 1)).div (((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp ha).div_const (W:ℝ))

theorem measurable_sample_entry (i : Fin (n+1)) (j k : Fin (n+2)) :
    Measurable (fun ω ↦
      (pathBlocks (sample W M R ω).p (sample W M R ω).s (sample W M R ω).x
        (sample W M R ω).t (sample W M R ω).q i).entry i j k) := by
  have hp : Measurable (fun ω ↦ (sample W M R ω).p i) := measurable_share i 0
  have hs : Measurable (fun ω ↦ (sample W M R ω).s i) := measurable_share i 2
  have hq := measurable_sample_q (W := W) (M := M) (R := R)
  have hb := measurable_sample_b (W := W) (M := M) (R := R) i
  change Measurable (fun ω ↦ (edgeBlock ((sample W M R ω).p i) ((sample W M R ω).s i)
    ((sample W M R ω).q * (sample W M R ω).b i)).entry i j k)
  simp only [Block.entry,edgeBlock]
  split_ifs <;> fun_prop

theorem sample_weight (i : Fin (n+1)) :
    MeasPoly (fun ω ↦ weightedVar (sample W M R ω).S i) :=
  (MeasPoly.scalar (measurable_sample_S _)).mul (MeasPoly.const _)

theorem sample_matrix (i j : Fin n) :
    MeasPoly (fun ω ↦ (sample W M R ω).matrix i j) := by
  simp only [Fiber.matrix,edgeMatrix_eq,fullMatrix,Matrix.submatrix_apply,Matrix.of_apply]
  apply MeasPoly.sum
  intro k _
  exact (sample_weight k).mul (MeasPoly.scalar (measurable_sample_entry _ _ _))

theorem sample_smooth {p : Position n → MvPolynomial (Fin (n+1)) ℝ} (hp : MeasPoly p) :
    Measurable (fun ω ↦ (sample W M R ω).smooth (p ω)) := by
  have ha := measurable_sample_a (W := W) (M := M) (R := R)
  have ht : Measurable (fun ω i ↦ (sample W M R ω).a i - 1) :=
    (measurable_of_countable (fun k : Fin (n+1) → ℕ ↦ fun i ↦ k i - 1)).comp ha
  exact measurable_functional OpenAdjacent ha ht (measurable_sample_χ (M := M) (W := W) (R := R)) hp

theorem measurable_sample_mark (i : Fin (n+1)) :
    Measurable (fun ω ↦ (sample W M R ω).mark i) := by
  apply sample_smooth
  exact (sample_weight _).mul (MeasPoly.det sample_matrix)

theorem sample_mixed (A : Finset (Fin (n+1))) (e : Fin n) :
    MeasPoly (fun ω ↦ mixedEntry A (sample W M R ω).μ (sample W M R ω).b e) := by
  have hm (i) : Measurable (fun ω ↦ (sample W M R ω).μ i) :=
    (measurable_pi_apply _).comp measurable_snd.fst
  have hb := measurable_sample_b (W := W) (M := M) (R := R)
  exact ((MeasPoly.scalar ((hm _).mul (hb _))).mul (MeasPoly.const _)).sub
    ((MeasPoly.scalar ((hm _).mul (hb _))).mul (MeasPoly.const _))

theorem measurable_sample_spectral (A : Finset (Fin (n+1))) :
    Measurable (fun ω ↦ (sample W M R ω).spectral A) := by
  unfold Fiber.spectral
  simp only [det_spectralPencil, border_mark, quadraticAdj]
  apply sample_smooth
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


theorem spectral_integrable {ν : Measure (Position n)} {L : ℕ} {δ : ℝ}
    {τ : Fin (n+1) → ℝ}
    (hδ : 0 < δ) (hε : ∀ i, edgeScale (active (n+1) L) τ i ≤ 2)
    (h : ∀ᵐ ω ∂ν, (sample W M R ω).Regular (active (n+1) L) δ (100/δ^2) τ
      (edgeScale (active (n+1) L) τ))
    (hi : ∀ i, Integrable (fun ω ↦ (sample W M R ω).mark i) ν)
    (hi' : ∀ i, Integrable (fun ω ↦ (sample W M R ω).markPlus i) ν) :
    Integrable (fun ω ↦ (sample W M R ω).spectral (active (n+1) L)) ν := by
  have ht := target_integrable hδ h hi
  have he := (integrate_markedError (A := active (n+1) L) (δ := δ)
    (D := 10*(100/δ^2)^2) (τ := τ) (ε := edgeScale (active (n+1) L) τ) hi hi').1
  refine (he.add ht.abs).mono' (measurable_sample_spectral _).aestronglyMeasurable ?_
  filter_upwards [h] with ω hω
  rw [Real.norm_eq_abs]
  have hb := abs_sub_le ((sample W M R ω).spectral (active (n+1) L))
    (sample W M R ω).markedTarget 0
  rw [sub_zero,sub_zero] at hb
  exact hb.trans (add_le_add (hω.estimate (active_interval _ _) hδ hε) le_rfl)

end NHBandPoisson.RevisedOpen
