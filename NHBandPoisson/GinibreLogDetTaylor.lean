module

public import NHBandPoisson.GinibreLogDetDerivative
public import NHBandPoisson.GinibreLocalAngularAlgebra
public import Mathlib.Analysis.Complex.RealDeriv

/-! Uniform fourth- and fifth-order remainders for the log determinant and inverse trace near the identity. -/

@[expose] public noncomputable section

open Matrix Filter Set
open scoped Matrix.Norms.Elementwise Topology

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

private theorem nonsing_inv_one_add_smul_mul_eq (E : M) (t : ℂ) (h : IsUnit ((1:M)+t • E).det) :
    ((1:M)+t • E)⁻¹*E =
      E-t • E^2+t^2 • E^3-t^3 • (((1:M)+t • E)⁻¹*E^4) := by
  let A := (1:M)+t • E
  have hInv := ginibre_nonsing_inv_sub_one_eq_cubic_remainder (t • E) h
  change A⁻¹-(1:M) = -(t • E)+(t • E)^2-A⁻¹*(t • E)^3 at hInv
  change A⁻¹*E = _
  rw [show A⁻¹*E = (A⁻¹-(1:M))*E+E by rw [Matrix.sub_mul,Matrix.one_mul,sub_add_cancel]]
  rw [hInv]
  simp only [smul_pow,Matrix.sub_mul,Matrix.add_mul,Matrix.neg_mul,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.mul_assoc,← pow_succ]
  rw [← pow_two E]
  unfold A
  abel

private theorem norm_inv_times_fourth_pow_trace (E A : M) {B : ℝ} (hB : 0 ≤ B) (hA : ‖A‖ ≤ B) :
    ‖(A*E^4).trace‖ ≤ B*(k:ℝ)^5*‖E‖^4 := by
  have hPow : ‖E^4‖ ≤ (k:ℝ)^3*‖E‖^4 := by
    rw [show E^4=E*E*E*E by simp only [pow_succ,pow_zero,Matrix.one_mul]]
    exact (norm_mul_four_ginibre E E E E).trans_eq (by ring)
  calc
    _ ≤ (k:ℝ)*‖A*E^4‖ := norm_trace_le_card_mul_entrywise_norm _
    _ ≤ (k:ℝ)*((k:ℝ)*‖A‖*‖E^4‖) := by gcongr; exact norm_mul_matrix_entrywise_le _ _
    _ ≤ (k:ℝ)*((k:ℝ)*B*((k:ℝ)^3*‖E‖^4)) := by gcongr
    _ = _ := by ring

def ginibreLogDetCubic (E : M) : ℂ := E.trace-(E^2).trace/2+(E^3).trace/3

theorem norm_log_det_one_add_sub_ginibreLogDetCubic_le (E : M) {B : ℝ} (hB : 0 ≤ B)
    (hPlane : ∀ t ∈ Icc (0:ℝ) 1, ((1:M)+(t:ℂ) • E).det ∈ Complex.slitPlane)
    (hInv : ∀ t ∈ Icc (0:ℝ) 1, ‖((1:M)+(t:ℂ) • E)⁻¹‖ ≤ B) :
    ‖Complex.log ((1:M)+E).det-ginibreLogDetCubic E‖ ≤ B*(k:ℝ)^5*‖E‖^4 := by
  let p (s : ℂ) := s*E.trace-s^2*(E^2).trace/2+s^3*(E^3).trace/3
  let f (t : ℝ) := Complex.log ((1:M)+(t:ℂ) • E).det-p (t:ℂ)
  let g (t : ℝ) := -((t:ℂ)^3)*((((1:M)+(t:ℂ) • E)⁻¹*E^4).trace)
  have hp (s : ℂ) :
      HasDerivAt p (E.trace-s*(E^2).trace+s^2*(E^3).trace) s := by
    have h := hasDerivAt_id s
    have h₁ := h.mul_const E.trace
    have h₂ := ((h.pow 2).mul_const (E^2).trace).div_const 2
    have h₃ := ((h.pow 3).mul_const (E^3).trace).div_const 3
    convert (h₁.sub h₂).add h₃ using 1
    · funext y
      simp only [p,Pi.add_apply,Pi.sub_apply,Pi.pow_apply,id_eq]
    · norm_num
      ring
  have hderiv (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt f (g t) t := by
    have h := ((hasDerivAt_log_det_one_add_smul E (t:ℂ) (hPlane t ht)).sub (hp (t:ℂ))).comp_ofReal
    have hU : IsUnit ((1:M)+(t:ℂ) • E).det :=
      isUnit_iff_ne_zero.mpr (Complex.slitPlane_ne_zero (hPlane t ht))
    have he : (((1:M)+(t:ℂ) • E)⁻¹*E).trace -
        (E.trace-(t:ℂ)*(E^2).trace+(t:ℂ)^2*(E^3).trace) = g t := by
      rw [nonsing_inv_one_add_smul_mul_eq E (t:ℂ) hU]
      unfold g
      simp only [Matrix.trace_sub,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul]
      ring
    rwa [he] at h
  have hNorm (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) : ‖g t‖ ≤ B*(k:ℝ)^5*‖E‖^4 := by
    unfold g
    rw [norm_mul,norm_neg,norm_pow,Complex.norm_real,Real.norm_of_nonneg ht.1]
    have hs : t^3 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ ht.1 ht.2.le 3
    refine (mul_le_of_le_one_left (norm_nonneg _) hs).trans ?_
    exact norm_inv_times_fourth_pow_trace E _ hB (hInv t (Ico_subset_Icc_self ht))
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht ↦ (hderiv t ht).hasDerivWithinAt) hNorm
  have h0 : f 0=0 := by simp [f,p]
  have h1 : f 1=Complex.log ((1:M)+E).det-ginibreLogDetCubic E := by simp [f,p,ginibreLogDetCubic]
  rwa [h0,h1,sub_zero] at h

private theorem nonsing_inv_one_add_smul_mul_eq_order_four (E : M) (t : ℂ)
    (h : IsUnit ((1 : M) + t • E).det) :
    ((1 : M) + t • E)⁻¹ * E =
      E - t • E ^ 2 + t ^ 2 • E ^ 3 - t ^ 3 • E ^ 4 +
        t ^ 4 • (((1 : M) + t • E)⁻¹ * E ^ 5) := by
  let A := (1 : M) + t • E
  have hMul : A⁻¹ * E ^ 4 + t • (A⁻¹ * E ^ 5) = E ^ 4 := by
    calc
      _ = A⁻¹ * (A * E ^ 4) := by
        unfold A
        rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, ← pow_succ',
          Matrix.mul_add, Matrix.mul_smul]
      _ = _ := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul A h, Matrix.one_mul]
  change A⁻¹ * E = _
  rw [nonsing_inv_one_add_smul_mul_eq E t h]
  change E - t • E ^ 2 + t ^ 2 • E ^ 3 - t ^ 3 • (A⁻¹ * E ^ 4) = _
  rw [eq_sub_of_add_eq hMul, smul_sub, smul_smul, ← pow_succ]
  abel

private theorem norm_inv_times_fifth_pow_trace (E A : M) {B : ℝ}
    (hB : 0 ≤ B) (hA : ‖A‖ ≤ B) :
    ‖(A * E ^ 5).trace‖ ≤ B * (k : ℝ) ^ 6 * ‖E‖ ^ 5 := by
  have hAE : ‖A * E‖ ≤ (k : ℝ) * B * ‖E‖ := by
    exact (norm_mul_matrix_entrywise_le A E).trans (by gcongr)
  rw [pow_succ' E, ← Matrix.mul_assoc]
  refine (norm_inv_times_fourth_pow_trace E (A * E) (by positivity) hAE).trans_eq ?_
  ring

def ginibreLogDetQuartic (E : M) : ℂ :=
  ginibreLogDetCubic E - (E ^ 4).trace / 4

theorem norm_log_det_one_add_sub_ginibreLogDetQuartic_le (E : M) {B : ℝ} (hB : 0 ≤ B)
    (hPlane : ∀ t ∈ Icc (0 : ℝ) 1, ((1 : M) + (t : ℂ) • E).det ∈ Complex.slitPlane)
    (hInv : ∀ t ∈ Icc (0 : ℝ) 1, ‖((1 : M) + (t : ℂ) • E)⁻¹‖ ≤ B) :
    ‖Complex.log ((1 : M) + E).det - ginibreLogDetQuartic E‖ ≤ B * (k : ℝ) ^ 6 * ‖E‖ ^ 5 := by
  let p (s : ℂ) := s * E.trace - s ^ 2 * (E ^ 2).trace / 2 +
    s ^ 3 * (E ^ 3).trace / 3 - s ^ 4 * (E ^ 4).trace / 4
  let f (t : ℝ) := Complex.log ((1 : M) + (t : ℂ) • E).det - p (t : ℂ)
  let g (t : ℝ) := ((t : ℂ) ^ 4) * ((((1 : M) + (t : ℂ) • E)⁻¹ * E ^ 5).trace)
  have hp (s : ℂ) : HasDerivAt p
      (E.trace - s * (E ^ 2).trace + s ^ 2 * (E ^ 3).trace - s ^ 3 * (E ^ 4).trace) s := by
    have h := hasDerivAt_id s
    have h₁ := h.mul_const E.trace
    have h₂ := ((h.pow 2).mul_const (E ^ 2).trace).div_const 2
    have h₃ := ((h.pow 3).mul_const (E ^ 3).trace).div_const 3
    have h₄ := ((h.pow 4).mul_const (E ^ 4).trace).div_const 4
    convert ((h₁.sub h₂).add h₃).sub h₄ using 1
    · funext y
      simp only [p, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, id_eq]
    · norm_num
      ring
  have hDeriv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt f (g t) t := by
    have h := ((hasDerivAt_log_det_one_add_smul E (t : ℂ) (hPlane t ht)).sub (hp (t : ℂ))).comp_ofReal
    have hU : IsUnit ((1 : M) + (t : ℂ) • E).det :=
      isUnit_iff_ne_zero.mpr (Complex.slitPlane_ne_zero (hPlane t ht))
    have he : (((1 : M) + (t : ℂ) • E)⁻¹ * E).trace -
        (E.trace - (t : ℂ) * (E ^ 2).trace + (t : ℂ) ^ 2 * (E ^ 3).trace -
          (t : ℂ) ^ 3 * (E ^ 4).trace) = g t := by
      rw [nonsing_inv_one_add_smul_mul_eq_order_four E (t : ℂ) hU]
      unfold g
      simp only [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
      ring
    rwa [he] at h
  have hNorm (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : ‖g t‖ ≤ B * (k : ℝ) ^ 6 * ‖E‖ ^ 5 := by
    unfold g
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.1]
    have htPow : t ^ 4 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ ht.1 ht.2.le 4
    refine (mul_le_of_le_one_left (norm_nonneg _) htPow).trans ?_
    exact norm_inv_times_fifth_pow_trace E _ hB (hInv t (Ico_subset_Icc_self ht))
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht ↦ (hDeriv t ht).hasDerivWithinAt) hNorm
  have h0 : f 0 = 0 := by simp [f, p]
  have h1 : f 1 = Complex.log ((1 : M) + E).det - ginibreLogDetQuartic E := by
    simp [f, p, ginibreLogDetQuartic, ginibreLogDetCubic]
  rwa [h0, h1, sub_zero] at h

private theorem trace_inv_one_add_sub_one_eq (E : M) (h : IsUnit ((1:M)+E).det) :
    (((1:M)+E)⁻¹-1).trace =
      -E.trace+(E^2).trace-(E^3).trace+(((1:M)+E)⁻¹*E^4).trace := by
  let A := (1:M)+E
  have hA : A⁻¹-1= -(A⁻¹*E) := by
    have h' := Matrix.nonsing_inv_mul A h
    change A⁻¹*((1:M)+E)=1 at h'
    rw [Matrix.mul_add,Matrix.mul_one] at h'
    calc
      _ = A⁻¹-(A⁻¹+A⁻¹*E) := by rw [h']
      _ = _ := by abel
  change (A⁻¹-1).trace=_
  rw [hA,Matrix.trace_neg]
  have h' := nonsing_inv_one_add_smul_mul_eq E 1 (by simpa using h)
  simp only [one_smul,one_pow] at h'
  change A⁻¹*E = _ at h'
  rw [h']
  simp only [Matrix.trace_add,Matrix.trace_sub]
  ring

def ginibreAngularLogCubicInDeviation (q : ℝ) (E : M) : ℂ :=
  (1-(q:ℂ))*E.trace+((q:ℂ)-1/2)*(E^2).trace+(1/3-(q:ℂ))*(E^3).trace

private theorem exists_ginibreLogDet_segment_near_one :
    ∃ δ > 0, ∀ E : M, ‖E‖ ≤ δ → ∀ t ∈ Icc (0 : ℝ) 1,
      ((1 : M) + (t : ℂ) • E).det ∈ Complex.slitPlane ∧
      ‖((1 : M) + (t : ℂ) • E)⁻¹‖ ≤ 2 := by
  have hDet : Continuous (fun A : M ↦ A.det.re) := Complex.continuous_re.comp continuous_id.matrix_det
  have hPos : ∀ᶠ A : M in 𝓝 (1:M), 0 < A.det.re :=
    continuousAt_const.eventually_lt hDet.continuousAt (by simp)
  obtain ⟨r,hr,hR⟩ := Metric.eventually_nhds_iff.mp hPos
  obtain ⟨s,hs,hS⟩ := exists_ginibreInverse_near_one (k:=k) zero_lt_one
  let δ := min (r/2) s
  have hδ : 0 < δ := lt_min (by positivity) hs
  refine ⟨δ,hδ,?_⟩
  intro E hE
  let A (t : ℝ) := (1:M)+(t:ℂ) • E
  have hNear (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖A t-(1:M)‖ ≤ δ := by
    rw [show A t-(1:M)=(t:ℂ) • E by unfold A; abel,norm_smul,Complex.norm_real,Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hE
  have hPlane (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : (A t).det ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    apply hR
    rw [dist_eq_norm]
    have h := (hNear t ht).trans (min_le_left _ _)
    linarith
  have hInv (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖(A t)⁻¹‖ ≤ 2 := by
    have h := (hS (A t) ((hNear t ht).trans (min_le_right _ _))).2
    have hOne : ‖(1:M)‖ ≤ 1 := (Matrix.norm_le_iff zero_le_one).mpr fun i j ↦ by
      by_cases h : i=j <;> simp [Matrix.one_apply,h]
    rw [show (A t)⁻¹=(A t)⁻¹-(1:M)+1 by abel]
    exact (norm_add_le _ _).trans ((add_le_add h.le hOne).trans_eq (by norm_num))
  exact fun t ht ↦ ⟨hPlane t ht, hInv t ht⟩

theorem exists_norm_ginibreAngularLog_sub_cubicInDeviation_le :
    ∃ δ > 0, ∀ E : M, ‖E‖ ≤ δ → ∀ q : ℝ, 0 ≤ q → q ≤ 1 →
      ‖Complex.log ((1:M)+E).det+(q:ℂ)*(((1:M)+E)⁻¹-1).trace-
        ginibreAngularLogCubicInDeviation q E‖ ≤ 4*(k:ℝ)^5*‖E‖^4 := by
  obtain ⟨δ, hδ, hNear⟩ := exists_ginibreLogDet_segment_near_one (k := k)
  refine ⟨δ, hδ, ?_⟩
  intro E hE q hq hq'
  let A (t : ℝ) := (1 : M) + (t : ℂ) • E
  have hPlane (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (A t).det ∈ Complex.slitPlane :=
    (hNear E hE t ht).1
  have hInv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖(A t)⁻¹‖ ≤ 2 :=
    (hNear E hE t ht).2
  have hL := norm_log_det_one_add_sub_ginibreLogDetCubic_le E (B:=2) (by norm_num) hPlane hInv
  have hU : IsUnit ((1:M)+E).det := isUnit_iff_ne_zero.mpr (by
    simpa only [A,Complex.ofReal_one,one_smul] using Complex.slitPlane_ne_zero (hPlane 1 (by norm_num)))
  have h1 : ‖((1:M)+E)⁻¹‖ ≤ 2 := by simpa only [A,Complex.ofReal_one,one_smul] using hInv 1 (by norm_num)
  have hI := norm_inv_times_fourth_pow_trace E ((1:M)+E)⁻¹ (B:=2) (by norm_num) h1
  rw [trace_inv_one_add_sub_one_eq E hU]
  have hEq :
      Complex.log ((1:M)+E).det+(q:ℂ)*(-E.trace+(E^2).trace-(E^3).trace+
        (((1:M)+E)⁻¹*E^4).trace)-ginibreAngularLogCubicInDeviation q E =
      (Complex.log ((1:M)+E).det-ginibreLogDetCubic E) +
        (q:ℂ)*(((1:M)+E)⁻¹*E^4).trace := by
    unfold ginibreLogDetCubic ginibreAngularLogCubicInDeviation
    ring
  rw [hEq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hq]
  have hQ := mul_le_of_le_one_left (norm_nonneg (((1:M)+E)⁻¹*E^4).trace) hq'
  linarith only [hL,hI,hQ]

theorem exists_norm_log_det_one_add_sub_ginibreLogDetQuartic_le :
    ∃ δ > 0, ∀ E : M, ‖E‖ ≤ δ →
      ‖Complex.log ((1 : M) + E).det - ginibreLogDetQuartic E‖ ≤ 2 * (k : ℝ) ^ 6 * ‖E‖ ^ 5 := by
  obtain ⟨δ, hδ, hNear⟩ := exists_ginibreLogDet_segment_near_one (k := k)
  refine ⟨δ, hδ, fun E hE ↦ ?_⟩
  exact norm_log_det_one_add_sub_ginibreLogDetQuartic_le E (by norm_num)
    (fun t ht ↦ (hNear E hE t ht).1) (fun t ht ↦ (hNear E hE t ht).2)

private theorem trace_inv_one_add_sub_one_eq_order_four (E : M) (h : IsUnit ((1 : M) + E).det) :
    (((1 : M) + E)⁻¹ - 1).trace =
      -E.trace + (E ^ 2).trace - (E ^ 3).trace + (E ^ 4).trace -
        (((1 : M) + E)⁻¹ * E ^ 5).trace := by
  let A := (1 : M) + E
  have hMul : A⁻¹ + A⁻¹ * E = (1 : M) := by
    have h' := Matrix.nonsing_inv_mul A h
    change A⁻¹ * ((1 : M) + E) = 1 at h'
    simpa only [Matrix.mul_add, Matrix.mul_one] using h'
  have hA : A⁻¹ - 1 = -(A⁻¹ * E) := by
    rw [← hMul]
    abel
  change (A⁻¹ - 1).trace = _
  rw [hA, Matrix.trace_neg]
  have h' := nonsing_inv_one_add_smul_mul_eq_order_four E 1 (by simpa using h)
  simp only [one_smul, one_pow] at h'
  change A⁻¹ * E = _ at h'
  rw [h']
  simp only [Matrix.trace_add, Matrix.trace_sub]
  ring

def ginibreAngularLogQuarticInDeviation (q : ℝ) (E : M) : ℂ :=
  ginibreAngularLogCubicInDeviation q E + ((q : ℂ) - 1 / 4) * (E ^ 4).trace

theorem exists_norm_ginibreAngularLog_sub_quarticInDeviation_le :
    ∃ δ > 0, ∀ E : M, ‖E‖ ≤ δ → ∀ q : ℝ, 0 ≤ q → q ≤ 1 →
      ‖Complex.log ((1 : M) + E).det + (q : ℂ) * (((1 : M) + E)⁻¹ - 1).trace -
        ginibreAngularLogQuarticInDeviation q E‖ ≤ 4 * (k : ℝ) ^ 6 * ‖E‖ ^ 5 := by
  obtain ⟨δ, hδ, hNear⟩ := exists_ginibreLogDet_segment_near_one (k := k)
  refine ⟨δ, hδ, ?_⟩
  intro E hE q hq hq'
  have hL := norm_log_det_one_add_sub_ginibreLogDetQuartic_le E (B := 2) (by norm_num)
    (fun t ht ↦ (hNear E hE t ht).1) (fun t ht ↦ (hNear E hE t ht).2)
  have hU : IsUnit ((1 : M) + E).det := isUnit_iff_ne_zero.mpr (by
    simpa only [Complex.ofReal_one, one_smul] using
      Complex.slitPlane_ne_zero (hNear E hE 1 (by norm_num)).1)
  have hInv : ‖((1 : M) + E)⁻¹‖ ≤ 2 := by
    simpa only [Complex.ofReal_one, one_smul] using (hNear E hE 1 (by norm_num)).2
  have hI := norm_inv_times_fifth_pow_trace E ((1 : M) + E)⁻¹ (B := 2) (by norm_num) hInv
  rw [trace_inv_one_add_sub_one_eq_order_four E hU]
  have hEq :
      Complex.log ((1 : M) + E).det + (q : ℂ) *
        (-E.trace + (E ^ 2).trace - (E ^ 3).trace + (E ^ 4).trace -
          (((1 : M) + E)⁻¹ * E ^ 5).trace) - ginibreAngularLogQuarticInDeviation q E =
      (Complex.log ((1 : M) + E).det - ginibreLogDetQuartic E) -
        (q : ℂ) * (((1 : M) + E)⁻¹ * E ^ 5).trace := by
    unfold ginibreLogDetQuartic ginibreLogDetCubic
      ginibreAngularLogQuarticInDeviation ginibreAngularLogCubicInDeviation
    ring
  rw [hEq]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq]
  have hQ := mul_le_of_le_one_left (norm_nonneg (((1 : M) + E)⁻¹ * E ^ 5).trace) hq'
  linarith only [hL, hI, hQ]

end NHBandPoisson
