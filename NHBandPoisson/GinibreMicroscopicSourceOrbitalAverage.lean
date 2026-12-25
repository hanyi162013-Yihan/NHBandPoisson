module

public import NHBandPoisson.GinibreMicroscopicSourceOrbitalContinuity
public import NHBandPoisson.GinibreClosedHeightReadout

/-! The averaged orbital source is close to its initial-height value
whenever the angular prefixes have small mean squared displacement. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise BigOperators

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "U" => ComplexUnitary (Fin k)

def ginibreOrbitalTrace (D : M) (u : U) : ℂ :=
  (ginibreConjugatedSource D u*Dᴴ).trace

def ginibreOrbitalHeightAverage {l : ℕ} (D : M) (a : U) (x : Fin (l+1) → U) : ℂ :=
  (((l+1:ℝ)⁻¹:ℝ):ℂ)*∑ i, ginibreOrbitalTrace D (ginibreClosedHeightReadout a x i)

def ginibreOrbitalDriftBound (D : M) : ℝ := 2*(k:ℝ)^4*‖D‖^2

theorem ginibreOrbitalDriftBound_diagonal_le (v : Fin k → ℂ) {A : ℝ} (hA : ‖v‖≤A) :
    ginibreOrbitalDriftBound (Matrix.diagonal v)≤2*(k:ℝ)^4*A^2 := by
  unfold ginibreOrbitalDriftBound
  rw [Matrix.norm_diagonal]
  gcongr

theorem continuous_ginibreOrbitalTrace (D : M) : Continuous (ginibreOrbitalTrace D) := by
  unfold ginibreOrbitalTrace ginibreConjugatedSource
  exact continuous_finsetSum _ (fun i _ ↦
    continuous_apply i |>.comp (continuous_apply i |>.comp
      (((continuous_subtype_val.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul
        continuous_subtype_val).matrix_mul continuous_const)))

theorem measurable_ginibreOrbitalHeightAverage {l : ℕ} (D : M) :
    Measurable (fun p : U × (Fin (l+1) → U) ↦ ginibreOrbitalHeightAverage D p.1 p.2) := by
  unfold ginibreOrbitalHeightAverage
  exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
    (continuous_ginibreOrbitalTrace D).measurable.comp
      ((measurable_pi_apply i).comp (measurable_ginibreClosedHeightReadout l)))

theorem norm_ginibreOrbitalTrace_le (D : M) (u : U) :
    ‖ginibreOrbitalTrace D u‖≤(k:ℝ)^4*‖D‖^2 := by
  unfold ginibreOrbitalTrace
  calc
    _ ≤ (k:ℝ)*‖ginibreConjugatedSource D u*Dᴴ‖ := norm_trace_le_card_mul_entrywise_norm _
    _ ≤ (k:ℝ)*((k:ℝ)*‖ginibreConjugatedSource D u‖*‖Dᴴ‖) :=
      mul_le_mul_of_nonneg_left (norm_mul_matrix_entrywise_le _ _) (by positivity)
    _ ≤ (k:ℝ)*((k:ℝ)*((k:ℝ)^2*‖D‖)*‖D‖) := by
      rw [Matrix.norm_conjTranspose]
      gcongr
      exact norm_ginibreConjugatedSource_le _ _
    _ = _ := by ring

theorem re_ginibreOrbitalTrace_le_drift (D : M) (u : U) :
    (ginibreOrbitalTrace D u).re≤ginibreOrbitalDriftBound D := by
  refine ((Complex.re_le_norm _).trans (norm_ginibreOrbitalTrace_le _ _)).trans ?_
  unfold ginibreOrbitalDriftBound
  rw [mul_assoc]
  exact le_mul_of_one_le_left (by positivity) (by norm_num)

theorem norm_ginibreOrbitalHeightAverage_sub_uniform_le {l : ℕ}
    (D : M) (u : U) (x : Fin (l+1) → U) :
    ‖ginibreOrbitalHeightAverage D u x-ginibreOrbitalTrace D u‖≤2*(k:ℝ)^4*‖D‖^2 := by
  let L := (l+1:ℝ)
  let C := (k:ℝ)^4*‖D‖^2
  have hL : 0<L := by unfold L; positivity
  have hA : ‖ginibreOrbitalHeightAverage D u x‖≤C := by
    unfold ginibreOrbitalHeightAverage
    change ‖((L⁻¹:ℝ):ℂ)*(∑ i, ginibreOrbitalTrace D (ginibreClosedHeightReadout u x i))‖≤C
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hL.le)]
    calc
      _ ≤ L⁻¹*(∑ i, ‖ginibreOrbitalTrace D (ginibreClosedHeightReadout u x i)‖) :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hL.le)
      _ ≤ L⁻¹*(∑ _ : Fin (l+1), C) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun _ _ ↦ norm_ginibreOrbitalTrace_le D _))
          (inv_nonneg.mpr hL.le)
      _ = _ := by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
        change L⁻¹*(L*C)=C
        rw [← mul_assoc,inv_mul_cancel₀ hL.ne',one_mul]
  exact (norm_sub_le _ _).trans ((add_le_add hA (norm_ginibreOrbitalTrace_le _ _)).trans_eq (by unfold C; ring))

set_option maxHeartbeats 1800000 in
theorem norm_ginibreOrbitalHeightAverage_sub_le {l : ℕ} (D : M) (a : U) (x : Fin (l+1) → U) :
    let L := (l+1:ℝ)
    let d (i : Fin (l+1)) := ginibreUnitaryChordalLength
      (ginibreOrderedFinProduct (x ∘ Fin.castLE i.isLt.le))
    let C := 2*(k:ℝ)^4*‖D‖^2
    ‖ginibreOrbitalHeightAverage D a x-ginibreOrbitalTrace D a‖≤C*L⁻¹*∑ i, d i := by
  intro L d C
  let F (i : Fin (l+1)) := ginibreOrbitalTrace D (ginibreClosedHeightReadout a x i)
  let M₀ := ginibreOrbitalTrace D a
  have hL : 0<L := by unfold L; positivity
  have hEq : ginibreOrbitalHeightAverage D a x-M₀ =
      (L⁻¹:ℝ)*(∑ i, (F i-M₀)) := by
    unfold ginibreOrbitalHeightAverage
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_sub]
    have hC : ((l+1:ℕ):ℂ)=(L:ℂ) := by
      unfold L
      push_cast
      rfl
    rw [hC,← mul_assoc,← Complex.ofReal_mul,inv_mul_cancel₀ hL.ne',Complex.ofReal_one,one_mul]
  have hF (i : Fin (l+1)) : ‖F i-M₀‖≤C*d i := by
    have h := norm_trace_ginibreConjugatedSource_sub_le_chordal D (ginibreClosedHeightReadout a x i) a
    unfold ginibreClosedHeightReadout at h
    rw [inv_mul_cancel_left] at h
    exact h
  rw [hEq,norm_mul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hL.le)]
  calc
    _ ≤ L⁻¹*(∑ i, ‖F i-M₀‖) := mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hL.le)
    _ ≤ L⁻¹*(∑ i, C*d i) := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun i _ ↦ hF i)) (inv_nonneg.mpr hL.le)
    _ = L⁻¹*(C*∑ i, d i) := by rw [← Finset.mul_sum]
    _ = _ := by ring

set_option maxHeartbeats 1500000 in
theorem sq_norm_ginibreOrbitalHeightAverage_sub_le {l : ℕ} (D : M) (a : U) (x : Fin (l+1) → U) :
    let L := (l+1:ℝ)
    let d (i : Fin (l+1)) := ginibreAngularStepEnergy
      (ginibreOrderedFinProduct (x ∘ Fin.castLE i.isLt.le))
    let C := 2*(k:ℝ)^4*‖D‖^2
    ‖ginibreOrbitalHeightAverage D a x-ginibreOrbitalTrace D a‖^2≤C^2*L⁻¹*∑ i, d i := by
  intro L d C
  let w (i : Fin (l+1)) := Real.sqrt (d i)
  have hL : 0<L := by unfold L; positivity
  have hC : 0≤C := by unfold C; positivity
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_ginibreOrbitalHeightAverage_sub_le D a x) 2
  change _≤(C*L⁻¹*(∑ i, w i))^2 at h
  refine h.trans ?_
  have hW := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin (l+1) ↦ (1:ℝ)) w
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one,mul_one] at hW
  have hW' : (∑ i, w i)^2≤L*(∑ i, d i) := by
    apply hW.trans_eq
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (ginibreAngularStepEnergy_nonneg _)
  rw [mul_pow,mul_pow]
  exact (mul_le_mul_of_nonneg_left hW' (mul_nonneg (sq_nonneg C) (sq_nonneg L⁻¹))).trans_eq (by field_simp)

end NHBandPoisson
