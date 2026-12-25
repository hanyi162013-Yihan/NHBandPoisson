module

public import NHBandPoisson.CrossoverConeWeylFactorIndependence

/-! Logarithmic differences of successive leading principal determinants
read off the logarithms of the squared Cholesky pivots. -/

@[expose] public noncomputable section

open Function Matrix MeasureTheory Set
open scoped ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "X[" k "]" => Fin k → ℝ

def crossoverConeLeadingCorner {k : ℕ} (Q : M[k+1]) : M[k] :=
  Q.submatrix Fin.castSucc Fin.castSucc

theorem continuous_crossoverConeLeadingCorner (k : ℕ) :
    Continuous (crossoverConeLeadingCorner : M[k+1] → M[k]) :=
  continuous_matrix fun i j ↦ continuous_id.matrix_elem i.castSucc j.castSucc

theorem crossoverConeLeadingCorner_posDef {k : ℕ} {Q : M[k+1]} (hQ : Q.PosDef) :
    (crossoverConeLeadingCorner Q).PosDef :=
  hQ.submatrix (Fin.castSucc_injective k)

def crossoverConePrincipalLogDiagonal : (k : ℕ) → M[k] → X[k]
  | 0,_ => fun i ↦ i.elim0
  | k+1,Q =>
    let B := crossoverConeLeadingCorner Q
    Fin.snoc (crossoverConePrincipalLogDiagonal k B) (Real.log Q.det.re-Real.log B.det.re)

theorem sum_crossoverConePrincipalLogDiagonal (k : ℕ) (Q : M[k]) :
    ∑ i, crossoverConePrincipalLogDiagonal k Q i = Real.log Q.det.re := by
  induction k with
  | zero => simp [Matrix.det_fin_zero]
  | succ k ih =>
    simp only [crossoverConePrincipalLogDiagonal,Fin.sum_univ_castSucc,Fin.snoc_castSucc,Fin.snoc_last,ih]
    ring

theorem continuousOn_crossoverConePrincipalLogDiagonal (k : ℕ) :
    ContinuousOn (crossoverConePrincipalLogDiagonal k) {Q : M[k] | Q.PosDef} := by
  induction k with
  | zero => exact (continuous_pi fun i : Fin 0 ↦ i.elim0).continuousOn
  | succ k ih =>
    have hC := continuous_crossoverConeLeadingCorner k
    have hB : Set.MapsTo (crossoverConeLeadingCorner : M[k+1] → M[k])
        {Q : M[k+1] | Q.PosDef} {Q : M[k] | Q.PosDef} :=
      fun _ hQ ↦ crossoverConeLeadingCorner_posDef hQ
    have hL : ContinuousOn (fun Q : M[k+1] ↦ Real.log Q.det.re) {Q : M[k+1] | Q.PosDef} := by
      intro Q hQ
      have h : Continuous (fun Q : M[k+1] ↦ Q.det.re) := Complex.continuous_re.comp continuous_id.matrix_det
      have hlog : ContinuousAt Real.log Q.det.re := Real.continuousAt_log (Complex.pos_iff.mp hQ.det_pos).1.ne'
      have hcomp := hlog.comp (f := fun R : M[k+1] ↦ R.det.re) (h.continuousAt (x := Q))
      exact hcomp.continuousWithinAt
    have hR : ContinuousOn (fun B : M[k] ↦ Real.log B.det.re) {Q : M[k] | Q.PosDef} := by
      intro B hB
      have h : Continuous (fun B : M[k] ↦ B.det.re) := Complex.continuous_re.comp continuous_id.matrix_det
      have hlog : ContinuousAt Real.log B.det.re := Real.continuousAt_log (Complex.pos_iff.mp hB.det_pos).1.ne'
      have hcomp := hlog.comp (f := fun R : M[k] ↦ R.det.re) (h.continuousAt (x := B))
      exact hcomp.continuousWithinAt
    apply continuousOn_pi.mpr
    intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [crossoverConePrincipalLogDiagonal,Fin.snoc_last]
      exact hL.sub (hR.comp hC.continuousOn hB)
    · simp only [crossoverConePrincipalLogDiagonal,Fin.snoc_castSucc]
      exact (continuous_apply j).comp_continuousOn (ih.comp hC.continuousOn hB)

theorem measurable_crossoverConePrincipalLogDiagonal (k : ℕ) :
    Measurable (crossoverConePrincipalLogDiagonal k) := by
  induction k with
  | zero => exact Measurable.of_eval fun i : Fin 0 ↦ i.elim0
  | succ k ih =>
    have hC := (continuous_crossoverConeLeadingCorner k).measurable
    have hL : ∀ {n : ℕ}, Measurable (fun Q : M[n] ↦ Real.log Q.det.re) :=
      fun {n} ↦ Real.measurable_log.comp (Complex.continuous_re.comp
        (continuous_id : Continuous (id : M[n] → M[n])).matrix_det).measurable
    apply Measurable.of_eval
    intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [crossoverConePrincipalLogDiagonal,Fin.snoc_last]
      exact hL.sub (hL.comp hC)
    · simp only [crossoverConePrincipalLogDiagonal,Fin.snoc_castSucc]
      exact (measurable_pi_apply j).comp (ih.comp hC)

def crossoverConePrincipalPower {k : ℕ} (s : X[k]) (Q : M[k]) : ℝ :=
  Real.exp (∑ i, s i*crossoverConePrincipalLogDiagonal k Q i)

theorem crossoverConePrincipalPower_pos {k : ℕ} (s : X[k]) (Q : M[k]) :
    0 < crossoverConePrincipalPower s Q :=
  Real.exp_pos _

theorem continuousOn_crossoverConePrincipalPower {k : ℕ} (s : X[k]) :
    ContinuousOn (crossoverConePrincipalPower s) {Q : M[k] | Q.PosDef} := by
  unfold crossoverConePrincipalPower
  apply Real.continuous_exp.comp_continuousOn
  apply continuousOn_finsetSum
  intro i _
  exact ((continuous_apply i).comp_continuousOn (continuousOn_crossoverConePrincipalLogDiagonal k)).const_mul _

theorem measurable_crossoverConePrincipalPower {k : ℕ} (s : X[k]) :
    Measurable (crossoverConePrincipalPower s) := by
  unfold crossoverConePrincipalPower
  apply Real.measurable_exp.comp
  apply Finset.measurable_sum
  intro i _
  exact ((measurable_pi_apply i).comp (measurable_crossoverConePrincipalLogDiagonal k)).const_mul _

theorem crossoverConePrincipalPower_succ {k : ℕ} (s : X[k+1]) (Q : M[k+1]) :
    crossoverConePrincipalPower s Q =
      Real.exp (s (Fin.last k)*Real.log Q.det.re) *
      crossoverConePrincipalPower (fun i ↦ s i.castSucc-s (Fin.last k)) (crossoverConeLeadingCorner Q) := by
  unfold crossoverConePrincipalPower
  rw [← Real.exp_add]
  congr 1
  rw [Fin.sum_univ_castSucc]
  simp only [crossoverConePrincipalLogDiagonal,Fin.snoc_castSucc,Fin.snoc_last,sub_mul,Finset.sum_sub_distrib,
    ← Finset.mul_sum,sum_crossoverConePrincipalLogDiagonal]
  ring

theorem crossoverConeLeadingCorner_gram {k : ℕ} {A : M[k+1]} (hA : A.IsLowerTriangular) :
    crossoverConeLeadingCorner (A*Aᴴ) = crossoverConeLeadingCorner A*(crossoverConeLeadingCorner A)ᴴ := by
  ext i j
  simp only [crossoverConeLeadingCorner,Matrix.submatrix_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Fin.sum_univ_castSucc]
  have h := hA (i := i.castSucc) (j := Fin.last k) i.isLt
  rw [h,zero_mul,add_zero]

theorem log_det_gram_eq_sum_log_diag_of_lower {k : ℕ} {A : M[k]}
    (hL : A.IsLowerTriangular) (hP : ∀ i, 0 < A i i) :
    Real.log (A*Aᴴ).det.re = ∑ i, 2*Real.log (A i i).re := by
  have hp (i : Fin k) : 0 < (A i i).re := (Complex.pos_iff.mp (hP i)).1
  have hDiag (i : Fin k) : A i i = ((A i i).re : ℂ) := by
    apply Complex.ext
    · simp
    · exact (Complex.pos_iff.mp (hP i)).2.symm
  have hDet : A.det = ((∏ i, (A i i).re : ℝ) : ℂ) := by
    rw [Matrix.det_of_isLowerTriangular A hL,Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun i _ ↦ hDiag i
  let p : ℝ := ∏ i, (A i i).re
  have hp₀ : 0<p := Finset.prod_pos fun i _ ↦ hp i
  change Real.log (A*Aᴴ).det.re = _
  rw [Matrix.det_mul,Matrix.det_conjTranspose,hDet]
  change Real.log (((p:ℂ)*star (p:ℂ)).re) = _
  rw [Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,Complex.ofReal_re,
    Real.log_mul hp₀.ne' hp₀.ne',← two_mul]
  unfold p
  rw [Real.log_prod (fun i _ ↦ (hp i).ne'),Finset.mul_sum]

theorem crossoverConePrincipalLogDiagonal_gram_of_lower {k : ℕ} {A : M[k]}
    (hL : A.IsLowerTriangular) (hP : ∀ i, 0 < A i i) :
    crossoverConePrincipalLogDiagonal k (A*Aᴴ) = fun i ↦ 2*Real.log (A i i).re := by
  induction k with
  | zero => exact Subsingleton.elim _ _
  | succ k ih =>
    let B := crossoverConeLeadingCorner A
    have hBL : B.IsLowerTriangular := fun {i j} hij ↦
      hL (i := i.castSucc) (j := j.castSucc) (Fin.castSucc_lt_castSucc_iff.mpr hij)
    have hBP (i : Fin k) : 0 < B i i := hP i.castSucc
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [crossoverConePrincipalLogDiagonal,Fin.snoc_last,crossoverConeLeadingCorner_gram hL,
        log_det_gram_eq_sum_log_diag_of_lower hL hP,Fin.sum_univ_castSucc]
      change _ - Real.log (B*Bᴴ).det.re = _
      rw [log_det_gram_eq_sum_log_diag_of_lower hBL hBP]
      change ((∑ j : Fin k, 2*Real.log (A j.castSucc j.castSucc).re)+
        2*Real.log (A (Fin.last k) (Fin.last k)).re) -
        (∑ j : Fin k, 2*Real.log (A j.castSucc j.castSucc).re) = _
      ring
    · simp only [crossoverConePrincipalLogDiagonal,Fin.snoc_castSucc,crossoverConeLeadingCorner_gram hL]
      exact congrFun (ih hBL hBP) j

end NHBandPoisson
