module

public import NHBandPoisson.CrossoverArcAlternatingMatrixWord
public import NHBandPoisson.CrossoverArcVolterraWord

/-! Iterating the causal integral gives the exact scalar alternating
integrals of the bipartite transfer matrix. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "M" => Matrix (Fin 2) (Fin 2) ℂ

def crossoverArcAlternatingIntegral : ℕ → (ℝ→ℂ) → (ℝ→ℂ) → ℝ→ℂ
  | 0, _, _ => fun _ ↦ 1
  | n+1, a, b => fun t ↦ ∫ s in (0:ℝ)..t, a s*crossoverArcAlternatingIntegral n b a s

theorem continuous_crossoverArcAlternatingIntegral_of_intervalIntegrable (n : ℕ) (a b : ℝ→ℂ)
    (ha : ∀ t, IntervalIntegrable a volume 0 t)
    (hb : ∀ t, IntervalIntegrable b volume 0 t) :
    Continuous (crossoverArcAlternatingIntegral n a b) := by
  induction n generalizing a b with
  | zero => exact continuous_const
  | succ n ih =>
    have hI (t : ℝ) : IntervalIntegrable
        (fun x ↦ a x*crossoverArcAlternatingIntegral n b a x) volume 0 t :=
      (ha t).mul_continuousOn (ih b a hb ha).continuousOn
    exact intervalIntegral.continuous_primitive (fun u v ↦ (hI u).symm.trans (hI v)) 0

theorem continuous_crossoverArcAlternatingIntegral (n : ℕ) (a b : ℝ→ℂ)
    (ha : Continuous a) (hb : Continuous b) :
    Continuous (crossoverArcAlternatingIntegral n a b) :=
  continuous_crossoverArcAlternatingIntegral_of_intervalIntegrable n a b
    (ha.intervalIntegrable 0) (hb.intervalIntegrable 0)

theorem crossoverArc_intervalIntegral_matrix_apply_of_integrable
    (F : ℝ→M) {t : ℝ} (hI : IntervalIntegrable F volume 0 t) (i j : Fin 2) :
    (∫ s in (0:ℝ)..t, F s) i j = ∫ s in (0:ℝ)..t, F s i j := by
  let L : M→L[ℂ]ℂ :=
    ({ toFun := fun A ↦ A i j
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : M→ₗ[ℂ]ℂ).toContinuousLinearMap
  exact (L.intervalIntegral_comp_comm hI).symm

theorem crossoverArc_intervalIntegral_matrix_apply
    (F : ℝ→M) (hf : Continuous F) (t : ℝ) (i j : Fin 2) :
    (∫ s in (0:ℝ)..t, F s) i j = ∫ s in (0:ℝ)..t, F s i j :=
  crossoverArc_intervalIntegral_matrix_apply_of_integrable F (hf.intervalIntegrable 0 t) i j

private theorem crossoverArc_intervalIntegrable_matrix_smul_add (a b : ℝ→ℂ) (A B : M) {t : ℝ}
    (ha : IntervalIntegrable a volume 0 t) (hb : IntervalIntegrable b volume 0 t) :
    IntervalIntegrable (fun s ↦ a s • A + b s • B) volume 0 t :=
  (show IntervalIntegrable (fun s ↦ a s • A) volume 0 t from
    ⟨ha.1.smul_const A,ha.2.smul_const A⟩).add
    ⟨hb.1.smul_const B,hb.2.smul_const B⟩

theorem intervalIntegrable_crossoverArcBipartiteCoupling (a b : ℝ→ℂ) {t : ℝ}
    (ha : IntervalIntegrable a volume 0 t) (hb : IntervalIntegrable b volume 0 t) :
    IntervalIntegrable (fun s ↦ crossoverArcBipartiteCoupling (a s) (b s)) volume 0 t := by
  have h (s : ℝ) : crossoverArcBipartiteCoupling (a s) (b s) =
      a s • crossoverArcBipartiteCoupling 1 0 + b s • crossoverArcBipartiteCoupling 0 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [crossoverArcBipartiteCoupling]
  simp_rw [h]
  exact crossoverArc_intervalIntegrable_matrix_smul_add _ _ _ _ ha hb

theorem intervalIntegrable_crossoverArcBipartiteDiagonal (a b : ℝ→ℂ) {t : ℝ}
    (ha : IntervalIntegrable a volume 0 t) (hb : IntervalIntegrable b volume 0 t) :
    IntervalIntegrable (fun s ↦ (Matrix.diagonal ![a s,b s]:M)) volume 0 t := by
  have h (s : ℝ) : (Matrix.diagonal ![a s,b s]:M) =
      a s • Matrix.diagonal ![1,0] + b s • Matrix.diagonal ![0,1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  simp_rw [h]
  exact crossoverArc_intervalIntegrable_matrix_smul_add _ _ _ _ ha hb

private theorem integral_crossoverArcBipartiteCoupling (a b : ℝ→ℂ)
    {t : ℝ} (ha : IntervalIntegrable a volume 0 t) (hb : IntervalIntegrable b volume 0 t) :
    (∫ s in (0:ℝ)..t, crossoverArcBipartiteCoupling (a s) (b s)) =
      crossoverArcBipartiteCoupling (∫ s in (0:ℝ)..t,a s) (∫ s in (0:ℝ)..t,b s) := by
  ext i j
  rw [crossoverArc_intervalIntegral_matrix_apply_of_integrable _
    (intervalIntegrable_crossoverArcBipartiteCoupling a b ha hb)]
  fin_cases i <;> fin_cases j <;> simp [crossoverArcBipartiteCoupling]

theorem integral_crossoverArcBipartiteDiagonal (a b : ℝ→ℂ)
    {t : ℝ} (ha : IntervalIntegrable a volume 0 t) (hb : IntervalIntegrable b volume 0 t) :
    (∫ s in (0:ℝ)..t, Matrix.diagonal ![a s,b s]) =
      (Matrix.diagonal ![(∫ s in (0:ℝ)..t,a s),(∫ s in (0:ℝ)..t,b s)]:M) := by
  ext i j
  rw [crossoverArc_intervalIntegral_matrix_apply_of_integrable _
    (intervalIntegrable_crossoverArcBipartiteDiagonal a b ha hb)]
  fin_cases i <;> fin_cases j <;> simp

private theorem crossoverArcBipartiteCoupling_mul_coupling (a b u v : ℂ) :
    crossoverArcBipartiteCoupling a b*crossoverArcBipartiteCoupling u v =
      Matrix.diagonal ![a*v,b*u] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [crossoverArcBipartiteCoupling, Matrix.mul_apply, Fin.sum_univ_two]

private theorem crossoverArcBipartiteCoupling_mul_diagonal (a b u v : ℂ) :
    crossoverArcBipartiteCoupling a b*Matrix.diagonal ![u,v] =
      crossoverArcBipartiteCoupling (a*v) (b*u) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [crossoverArcBipartiteCoupling, Matrix.mul_diagonal]

theorem crossoverArcVolterraWord_bipartite_eq_of_intervalIntegrable (a b : ℝ→ℂ)
    (ha : ∀ t, IntervalIntegrable a volume 0 t) (hb : ∀ t, IntervalIntegrable b volume 0 t)
    (n : ℕ) (t : ℝ) :
    let u := crossoverArcAlternatingIntegral n a b t
    let v := crossoverArcAlternatingIntegral n b a t
    crossoverArcVolterraWord (fun s ↦ crossoverArcBipartiteCoupling (a s) (b s)) n t =
      if n%2=0 then Matrix.diagonal ![u,v] else crossoverArcBipartiteCoupling u v := by
  induction n generalizing t with
  | zero =>
    simp only [crossoverArcVolterraWord, crossoverArcAlternatingIntegral, Nat.zero_mod, ite_true]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    have hU := continuous_crossoverArcAlternatingIntegral_of_intervalIntegrable n a b ha hb
    have hV := continuous_crossoverArcAlternatingIntegral_of_intervalIntegrable n b a hb ha
    change (∫ s in (0:ℝ)..t, crossoverArcBipartiteCoupling (a s) (b s)*
      crossoverArcVolterraWord (fun s ↦ crossoverArcBipartiteCoupling (a s) (b s)) n s) = _
    simp only [ih, crossoverArcAlternatingIntegral]
    by_cases h : n%2=0
    · have h' : (n+1)%2≠0 := by omega
      simp only [h, h', ite_true, ite_false, crossoverArcBipartiteCoupling_mul_diagonal]
      exact integral_crossoverArcBipartiteCoupling _ _
        ((ha t).mul_continuousOn hV.continuousOn) ((hb t).mul_continuousOn hU.continuousOn)
    · have h' : (n+1)%2=0 := by omega
      simp only [h, h', ite_true, ite_false, crossoverArcBipartiteCoupling_mul_coupling]
      exact integral_crossoverArcBipartiteDiagonal _ _
        ((ha t).mul_continuousOn hV.continuousOn) ((hb t).mul_continuousOn hU.continuousOn)

theorem crossoverArcVolterraWord_bipartite_eq (a b : ℝ→ℂ) (ha : Continuous a) (hb : Continuous b)
    (n : ℕ) (t : ℝ) :
    let u := crossoverArcAlternatingIntegral n a b t
    let v := crossoverArcAlternatingIntegral n b a t
    crossoverArcVolterraWord (fun s ↦ crossoverArcBipartiteCoupling (a s) (b s)) n t =
      if n%2=0 then Matrix.diagonal ![u,v] else crossoverArcBipartiteCoupling u v :=
  crossoverArcVolterraWord_bipartite_eq_of_intervalIntegrable a b
    (ha.intervalIntegrable 0) (hb.intervalIntegrable 0) n t

end NHBandPoisson
