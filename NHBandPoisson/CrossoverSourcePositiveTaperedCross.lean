module

public import NHBandPoisson.CrossoverSourcePositiveTaperedLocal

/-! The tapered cross term uses half of the retained quadratic source
energy, with explicit quartic and taper-gradient costs. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
local notation "M" => Matrix I I ℂ
local notation "G" => frameMassGram
local notation "g" => frameMassIncrement
local notation "S" => frameMassThreePointAverage
local notation "K" => (48*(Fintype.card I:ℝ))

def crossoverSourcePositiveTaperPrice (u v : ℝ) : ℝ := (u-v)^2 / max u v

omit [Fintype I] [DecidableEq I] [Nonempty I] in
private theorem matrix_ofReal_smul (x : ℝ) (A : M) : (x:ℂ) • A = x • A := by
  ext i j
  rw [Matrix.smul_apply,Matrix.smul_apply,Complex.real_smul,smul_eq_mul]

private theorem crossoverSourcePositiveTaper_young {X R C : ℝ} (hX : 0 ≤ X) :
    C*Real.sqrt (2*X)*R ≤ X/4 + 2*C^2*R^2 := by
  have h := sq_nonneg (Real.sqrt (2*X)/2-2*C*R)
  rw [sub_sq,div_pow,Real.sq_sqrt (by positivity : 0 ≤ 2*X)] at h
  nlinarith only [h]

private theorem crossoverSourcePositiveTaper_boundary_young {X r u v w C : ℝ} (hX : 0 ≤ X)
    (hw : 0 < w) (hEq : w=max u v) :
    |u-v| * (C*Real.sqrt (2*X)*r) ≤ w*X/4 + 2*C^2*r^2*crossoverSourcePositiveTaperPrice u v := by
  have h := mul_le_mul_of_nonneg_left (crossoverSourcePositiveTaper_young (C := C)
    (R := |u-v| * r/w) hX) hw.le
  refine le_trans ?_ (h.trans_eq ?_)
  · exact le_of_eq (by field_simp)
  · rw [crossoverSourcePositiveTaperPrice,← hEq]
    field_simp
    rw [sq_abs]

set_option maxHeartbeats 3900000 in
theorem norm_trace_crossoverSourcePositive_tapered_edge
    (e : Equiv.Perm J) (H : J → Mˣ) (T : M) (r w : J → ℝ) (i : J)
    (hw : ∀ j, w j ∈ Set.Icc (0:ℝ) 1) (hr : ∀ j, 0 ≤ r j)
    (hGood : ∀ j, (0 < w j ∨ 0 < w (e j)) → r j ≤ 1/20 ∧
      ‖(g e H j:M)-1‖ ≤ r j ∧ ‖((g e H j)⁻¹:Mˣ).val-1‖ ≤ r j) :
    let F := G ∘ H
    let A := S e F
    let X := crossoverSourcePositiveSiteCost e H T
    let ν := r (e.symm i)+r i+r (e i)
    ‖(Tᴴ*(F i-F (e i))*((w i:ℂ) • (A i)⁻¹-(w (e i):ℂ) • (A (e i))⁻¹)).trace‖ ≤
      (2*w i*X i + w (e i)*X (e i))/4 +
        2*K^2*((r i*ν)^2+(r i)^2*crossoverSourcePositiveTaperPrice (w i) (w (e i))) := by
  intro F A X ν
  let u := w i
  let v := w (e i)
  let P := Tᴴ*(F i-F (e i))
  let a := (A i)⁻¹
  let b := (A (e i))⁻¹
  let D := (P*(a-b)).trace
  let B := (P*(if u≤v then b else a)).trace
  have hu : u ∈ Set.Icc (0:ℝ) 1 := hw i
  have hv : v ∈ Set.Icc (0:ℝ) 1 := hw (e i)
  have hX (j : J) : 0 ≤ X j := crossoverSourcePositiveSiteCost_nonneg e H T j
  have hMin₀ : 0 ≤ min u v := le_min hu.1 hv.1
  have hEq : (P*((u:ℂ) • a-(v:ℂ) • b)).trace = (min u v) • D+(u-v) • B := by
    rw [matrix_ofReal_smul,matrix_ofReal_smul,crossover_tapered_sub_smul_eq,
      Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul]
  have h1 : (min u v)*‖D‖ ≤ u*X i/4 + 2*K^2*(r i*ν)^2 := by
    by_cases h : 0 < min u v
    · have hU : 0 < u := h.trans_le (min_le_left _ _)
      have hV : 0 < v := h.trans_le (min_le_right _ _)
      have hA := hGood (e.symm i) (.inr (by simpa only [e.apply_symm_apply] using hU))
      have hB := hGood i (.inl hU)
      have hC := hGood (e i) (.inl hV)
      have hD := norm_trace_crossoverSourcePositive_edge_inverseDifference e H T r i
        hA.1 hB.1 hC.1 hB.2.1 hC.2.1 hA.2.2
      change ‖D‖ ≤ K*Real.sqrt (2*X i)*r i*ν at hD
      have hY := crossoverSourcePositiveTaper_young (C := K) (R := r i*ν) (hX i)
      have hBound : (min u v)*‖D‖ ≤ (min u v)*(X i/4+2*K^2*(r i*ν)^2) := by
        exact mul_le_mul_of_nonneg_left (hD.trans (by rw [mul_assoc]; exact hY)) hMin₀
      refine hBound.trans ?_
      rw [mul_add,← mul_div_assoc]
      exact add_le_add (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_left u v) (hX i)) (by norm_num))
        (mul_le_of_le_one_left (by positivity) ((min_le_left u v).trans hu.2))
    · have hZ : min u v=0 := le_antisymm (le_of_not_gt h) hMin₀
      rw [hZ,zero_mul]
      positivity [hu.1,hX i]
  have h2 : |u-v| * ‖B‖ ≤ (u*X i+v*X (e i))/4+
      2*K^2*(r i)^2*crossoverSourcePositiveTaperPrice u v := by
    by_cases h : u=v
    · simp [h,crossoverSourcePositiveTaperPrice]
      positivity [hv.1,hX i,hX (e i)]
    rcases lt_or_gt_of_ne h with huv | hvu
    · have hV : 0 < v := hu.1.trans_lt huv
      have hA := hGood i (.inr hV)
      have hB := hGood (e i) (.inl hV)
      have hD := norm_trace_crossoverSourcePositive_edge_next_inverse e H T i hA.1 hB.1 hA.2.2 hB.2.1
      have hB' : ‖B‖ ≤ K*Real.sqrt (2*X (e i))*r i := by
        unfold B
        rw [ite_eq_left huv.le]
        exact hD.trans (by gcongr <;> first | exact hr i | norm_num)
      exact (mul_le_mul_of_nonneg_left hB' (abs_nonneg _)).trans
        ((crossoverSourcePositiveTaper_boundary_young (hX (e i)) hV (max_eq_right huv.le).symm).trans
          (by linarith only [mul_nonneg hu.1 (hX i)]))
    · have hU : 0 < u := hv.1.trans_lt hvu
      have hA := hGood (e.symm i) (.inr (by simpa only [e.apply_symm_apply] using hU))
      have hB := hGood i (.inl hU)
      have hD := norm_trace_crossoverSourcePositive_edge_inverse e H T i hA.1 hB.1 hA.2.2 hB.2.1
      have hB' : ‖B‖ ≤ K*Real.sqrt (2*X i)*r i := by
        unfold B
        rw [ite_eq_right (not_le_of_gt hvu)]
        exact hD.trans (by gcongr <;> first | exact hr i | norm_num)
      exact (mul_le_mul_of_nonneg_left hB' (abs_nonneg _)).trans
        ((crossoverSourcePositiveTaper_boundary_young (hX i) hU (max_eq_left hvu.le).symm).trans
          (by linarith only [mul_nonneg hv.1 (hX (e i))]))
  change ‖(P*((u:ℂ) • a-(v:ℂ) • b)).trace‖ ≤ _
  rw [hEq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hMin₀,Real.norm_eq_abs]
  change (min u v)*‖D‖+|u-v| * ‖B‖ ≤ (2*u*X i+v*X (e i))/4+
    2*K^2*((r i*ν)^2+(r i)^2*crossoverSourcePositiveTaperPrice u v)
  linarith only [h1,h2]

end NHBandPoisson
