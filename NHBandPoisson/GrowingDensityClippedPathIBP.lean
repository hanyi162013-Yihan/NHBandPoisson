module

public import NHBandPoisson.GrowingDensityOpenPathIBP

/-! Reindex the actual pinned open-path equations by integer offsets from
the pin and preserve them under normalization of the Gibbs density. -/

@[expose] public noncomputable section

open Function MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

def growingDensityPathOffset {n : ℕ} (pin : ℤ) (j : Fin n) : ℤ :=
  (j.val:ℤ)-pin

theorem growingDensityPathOffset_injective {n : ℕ} (pin : ℤ) :
    Injective (growingDensityPathOffset (n:=n) pin) := by
  intro a b h
  apply Fin.ext
  unfold growingDensityPathOffset at h
  omega

def growingDensityExtendPath {n : ℕ} {Ω : Type*} (pin : ℤ) (F : Fin n→Ω→ℝ) :
    ℤ→Ω→ℝ :=
  Function.extend (growingDensityPathOffset pin) F (fun _ _ ↦ 0)

@[simp] theorem growingDensityExtendPath_offset {n : ℕ} {Ω : Type*} (pin : ℤ)
    (F : Fin n→Ω→ℝ) (j : Fin n) :
    growingDensityExtendPath pin F (growingDensityPathOffset pin j)=F j :=
  (growingDensityPathOffset_injective pin).extend_apply _ _ j

theorem measurable_growingDensityExtendPath {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (pin : ℤ) (F : Fin n→Ω→ℝ) (hF : ∀ j, Measurable (F j)) (j : ℤ) :
    Measurable (growingDensityExtendPath pin F j) := by
  by_cases hj : ∃ a : Fin n, growingDensityPathOffset pin a=j
  · obtain ⟨a,rfl⟩ := hj
    simpa only [growingDensityExtendPath_offset] using hF a
  · unfold growingDensityExtendPath
    rw [Function.extend_apply' _ _ _ hj]
    exact measurable_const

theorem abs_growingDensityExtendPath_le {n : ℕ} {Ω : Type*} (pin : ℤ) (F : Fin n→Ω→ℝ)
    {K : ℝ} (hK : 0≤K) (hF : ∀ j x, |F j x|≤K) (j : ℤ) (x : Ω) :
    |growingDensityExtendPath pin F j x|≤K := by
  by_cases hj : ∃ a : Fin n, growingDensityPathOffset pin a=j
  · obtain ⟨a,rfl⟩ := hj
    simpa only [growingDensityExtendPath_offset] using hF a x
  · unfold growingDensityExtendPath
    rw [Function.extend_apply' _ _ _ hj,abs_zero]
    exact hK

theorem growingDensityOpenPath_integer_clipped_coordinate_ibp
    {n : ℕ} (pin : ℤ) (j k : Fin (n+1)) (W : ℝ) (q : Fin (n+2)→ℝ)
    (hq : ∀ b, 0≤q b ∧ q b≤1) (L : (Fin (n+1)→ℝ)→ℝ)
    {c : ℝ→ℝ} (hc : ContDiff ℝ 1 c) (hMeasL : Measurable L)
    (hDiffL : let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) j
      ∀ y : Fin n→ℝ, ∀ t : ℝ, DifferentiableAt ℝ (fun u ↦ L (e.symm (u,y))) t)
    (hMeasDL : Measurable (growingDensityPartialDeriv j L))
    (hMass : Integrable (fun x ↦ Real.exp (L x-W*openPathPotential q x)))
    {B C A : ℝ} (hB : ∀ t, |c t|≤B) (hC : ∀ t, |deriv c t|≤C)
    (hA : ∀ x, |growingDensityPartialDeriv j L x|≤A) (Z : ℝ≥0∞) :
    let μ := Z • growingDensityGibbsMeasure W (openPathPotential q) L
    let Y := growingDensityExtendPath pin (fun a x ↦ c (x a))
    let S := growingDensityExtendPath pin (fun a x ↦ openPathEdgeScore q x a)
    let P := growingDensityExtendPath pin (fun a ↦ growingDensityPartialDeriv a L)
    let a := growingDensityPathOffset pin j
    let b := growingDensityPathOffset pin k
    W*(∫ x,S a x*Y b x ∂μ)=
      (if a=b then ∫ x,deriv c (x k) ∂μ else 0) +(∫ x,Y b x*P a x ∂μ) := by
  classical
  dsimp only
  simp only [growingDensityExtendPath_offset, (growingDensityPathOffset_injective pin).eq_iff,
    integral_smul_measure,smul_eq_mul]
  have h := growingDensityOpenPath_clipped_coordinate_ibp j k W q hq L hc hMeasL hDiffL
    hMeasDL hMass hB hC hA
  dsimp only at h
  have hEq (x : Fin (n+1)→ℝ) : openPathEdgeScore q x j*c (x k)=c (x k)*openPathEdgeScore q x j :=
    mul_comm _ _
  simp_rw [hEq]
  by_cases hj : j=k
  · simp only [ite_eq_left hj] at *
    linear_combination Z.toReal*h
  · simp only [ite_eq_right hj,zero_add] at *
    linear_combination Z.toReal*h

theorem growingDensityOpenPath_integer_score_expectation
    {n : ℕ} (pin : ℤ) (j : Fin (n+1)) (W : ℝ) (q : Fin (n+2)→ℝ)
    (hq : ∀ b, 0≤q b ∧ q b≤1) (L : (Fin (n+1)→ℝ)→ℝ) (hMeasL : Measurable L)
    (hDiffL : let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) j
      ∀ y : Fin n→ℝ, ∀ t : ℝ, DifferentiableAt ℝ (fun u ↦ L (e.symm (u,y))) t)
    (hMeasDL : Measurable (growingDensityPartialDeriv j L))
    (hMass : Integrable (fun x ↦ Real.exp (L x-W*openPathPotential q x)))
    {A : ℝ} (hA : ∀ x, |growingDensityPartialDeriv j L x|≤A) (Z : ℝ≥0∞) :
    let μ := Z • growingDensityGibbsMeasure W (openPathPotential q) L
    let S := growingDensityExtendPath pin (fun a x ↦ openPathEdgeScore q x a)
    let P := growingDensityExtendPath pin (fun a ↦ growingDensityPartialDeriv a L)
    let a := growingDensityPathOffset pin j
    W*(∫ x,S a x ∂μ)=∫ x,P a x ∂μ := by
  have h := growingDensityOpenPath_integer_clipped_coordinate_ibp pin j j W q hq L
    (c:=fun _ ↦ 1) contDiff_const hMeasL hDiffL hMeasDL hMass
    (B:=1) (C:=0) (fun _ ↦ by simp) (fun _ ↦ by simp) hA Z
  dsimp only at h ⊢
  simp only [growingDensityExtendPath_offset] at h ⊢
  simpa using h

end NHBandPoisson
