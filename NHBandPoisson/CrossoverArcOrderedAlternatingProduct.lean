module

public import NHBandPoisson.CrossoverArcOrderedTimeIntegral
public import NHBandPoisson.CrossoverArcAlternatingIntegral

/-! Each nested alternating integral is the integral of the associated
sample product over a finite chronological simplex. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

def crossoverArcAlternatingSampleProduct : (n : ℕ) → (ℝ→ℂ) → (ℝ→ℂ) → (Fin n→ℝ) → ℂ
  | 0, _, _, _ => 1
  | n+1, a, b, t =>
    a (t (Fin.last n))*crossoverArcAlternatingSampleProduct n b a (fun i ↦ t i.castSucc)

theorem measurable_crossoverArcAlternatingSampleProduct (n : ℕ) (a b : ℝ→ℂ)
    (ha : Measurable a) (hb : Measurable b) :
    Measurable (crossoverArcAlternatingSampleProduct n a b) := by
  induction n generalizing a b with
  | zero => exact measurable_const
  | succ n ih =>
    exact (ha.comp (measurable_pi_apply (Fin.last n))).mul
      ((ih b a hb ha).comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc))

theorem norm_crossoverArcAlternatingSampleProduct_le (n : ℕ) (a b : ℝ→ℂ)
    {M u v : ℝ} (hM : 0≤M)
    (ha : ∀ x∈Icc u v, ‖a x‖≤M) (hb : ∀ x∈Icc u v, ‖b x‖≤M)
    (t : Fin n→ℝ) (ht : t∈crossoverArcOrderedTimeSimplex n u v) :
    ‖crossoverArcAlternatingSampleProduct n a b t‖≤M^n := by
  induction n generalizing a b with
  | zero => simp [crossoverArcAlternatingSampleProduct]
  | succ n ih =>
    have hPrefix : (fun i : Fin n ↦ t i.castSucc)∈crossoverArcOrderedTimeSimplex n u v :=
      ⟨fun _ _ hij ↦ ht.1 (Fin.castSucc_le_castSucc_iff.mpr hij),fun i ↦ ht.2 i.castSucc⟩
    simpa only [crossoverArcAlternatingSampleProduct,norm_mul,pow_succ,mul_comm M] using
      mul_le_mul (ha _ (ht.2 (Fin.last n))) (ih b a hb ha _ hPrefix) (norm_nonneg _) hM

theorem integrableOn_crossoverArcAlternatingSampleProduct (n : ℕ) (a b : ℝ→ℂ)
    (ha : Measurable a) (hb : Measurable b) {M u v : ℝ} (hM : 0≤M)
    (haB : ∀ x∈Icc u v, ‖a x‖≤M) (hbB : ∀ x∈Icc u v, ‖b x‖≤M) :
    IntegrableOn (crossoverArcAlternatingSampleProduct n a b) (crossoverArcOrderedTimeSimplex n u v) := by
  have hConst : IntegrableOn (fun _ : Fin n→ℝ ↦ M^n) (crossoverArcOrderedTimeSimplex n u v) :=
    (continuousOn_const.integrableOn_compact isCompact_Icc).mono_set
      (crossoverArcOrderedTimeSimplex_subset_cube n u v)
  apply hConst.mono' (measurable_crossoverArcAlternatingSampleProduct n a b ha hb).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (measurableSet_crossoverArcOrderedTimeSimplex n u v)] with t ht
  exact norm_crossoverArcAlternatingSampleProduct_le n a b hM haB hbB t ht

theorem crossoverArcAlternatingIntegral_eq_orderedSampleProduct (n : ℕ) (a b : ℝ→ℂ)
    (ha : Measurable a) (hb : Measurable b) {M t : ℝ} (hM : 0≤M) (ht : 0≤t)
    (haB : ∀ x∈Icc 0 t, ‖a x‖≤M) (hbB : ∀ x∈Icc 0 t, ‖b x‖≤M) :
    crossoverArcAlternatingIntegral n a b t =
      ∫ x in crossoverArcOrderedTimeSimplex n 0 t, crossoverArcAlternatingSampleProduct n a b x := by
  induction n generalizing a b t with
  | zero =>
    have h : crossoverArcOrderedTimeSimplex 0 0 t=univ := by
      ext x
      simp [crossoverArcOrderedTimeSimplex,Monotone]
    rw [h,Measure.restrict_univ]
    change 1=(∫ _ : Fin 0→ℝ, (1:ℂ) ∂Measure.pi (fun _ : Fin 0 ↦ volume))
    rw [Measure.pi_of_empty (fun _ : Fin 0 ↦ (volume:Measure ℝ)) 0,integral_dirac]
  | succ n ih =>
    rw [crossoverArc_integral_orderedTimeSimplex_snoc ht _
      (integrableOn_crossoverArcAlternatingSampleProduct _ a b ha hb hM haB hbB)]
    change (∫ x in (0:ℝ)..t, a x*crossoverArcAlternatingIntegral n b a x)=_
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le ht] at hx
    have hSub : Icc (0:ℝ) x ⊆ Icc 0 t:=Icc_subset_Icc_right hx.2
    simp only [crossoverArcAlternatingSampleProduct,Fin.snoc_last,Fin.snoc_castSucc,integral_const_mul]
    rw [ih b a hb ha hx.1 (fun y hy ↦ hbB y (hSub hy)) (fun y hy ↦ haB y (hSub hy))]

end NHBandPoisson
