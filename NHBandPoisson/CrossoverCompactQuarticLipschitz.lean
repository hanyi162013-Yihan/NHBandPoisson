module

public import NHBandPoisson.CrossoverCompactAngularQuartic

/-! Changing the two local logs changes the fourth-degree compact
coefficient by the perturbation size times the cube of their size. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

private theorem norm_matrixMul_sub_le (X Y U V : M) {a b c d : ℝ}
    (hX : ‖X-U‖≤a) (hY : ‖Y‖≤b) (hU : ‖U‖≤c) (hV : ‖Y-V‖≤d) :
    ‖X*Y-U*V‖≤a*b+c*d := by
  have hEq : X*Y-U*V=(X-U)*Y+U*(Y-V) := by noncomm_ring
  rw [hEq]
  refine (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans ?_) ((norm_mul_le _ _).trans ?_))
  · exact mul_le_mul hX hY (norm_nonneg _) ((norm_nonneg _).trans hX)
  · exact mul_le_mul hU hV (norm_nonneg _) ((norm_nonneg _).trans hU)

private theorem norm_crossoverAngularDev_sub_le [Nonempty (Fin k)] (X Y U V : M) {r h : ℝ}
    (hX : ‖X‖≤r) (hY : ‖Y‖≤r) (hU : ‖U‖≤r) (hV : ‖V‖≤r)
    (hXU : ‖X-U‖≤h) (hYV : ‖Y-V‖≤h) :
    ‖ginibreAngularDevLinear X Y-ginibreAngularDevLinear U V‖≤h ∧
      ‖ginibreAngularDevQuadratic X Y-ginibreAngularDevQuadratic U V‖≤r*h ∧
      ‖ginibreAngularDevCubic X Y-ginibreAngularDevCubic U V‖≤r^2*h ∧
      ‖crossoverCompactAngularDevQuartic X Y-crossoverCompactAngularDevQuartic U V‖≤r^3*h := by
  have hr : 0≤r := (norm_nonneg X).trans hX
  have hh : 0≤h := (norm_nonneg (X-U)).trans hXU
  have hPow (m : ℕ) : ‖X^(m+1)-U^(m+1)‖≤((m+1:ℕ):ℝ)*r^m*h :=
    (norm_crossoverNoncommPow_sub_pow_le hX hU m).trans (mul_le_mul_of_nonneg_left hXU (by positivity))
  have hPow' (m : ℕ) : ‖Y^(m+1)-V^(m+1)‖≤((m+1:ℕ):ℝ)*r^m*h :=
    (norm_crossoverNoncommPow_sub_pow_le hY hV m).trans (mul_le_mul_of_nonneg_left hYV (by positivity))
  refine ⟨?_,?_,?_,?_⟩
  · unfold ginibreAngularDevLinear
    rw [← smul_sub,show X-Y-(U-V)=(X-U)-(Y-V) by abel,norm_smul,norm_div,Complex.norm_I,Complex.norm_ofNat]
    have hs := (norm_sub_le (X-U) (Y-V)).trans (add_le_add hXU hYV)
    nlinarith only [hs,hh]
  · unfold ginibreAngularDevQuadratic
    rw [← smul_sub,show X^2+Y^2-(U^2+V^2)=(X^2-U^2)+(Y^2-V^2) by abel,
      norm_smul,norm_neg,norm_div,norm_one,Complex.norm_ofNat]
    have hs := (norm_add_le (X^2-U^2) (Y^2-V^2)).trans (add_le_add (hPow 1) (hPow' 1))
    norm_num at hs
    nlinarith only [hs,mul_nonneg hr hh]
  · unfold ginibreAngularDevCubic
    rw [← smul_sub,show X^3-Y^3-(U^3-V^3)=(X^3-U^3)-(Y^3-V^3) by abel,
      norm_smul,norm_neg,norm_div,Complex.norm_I,Complex.norm_ofNat]
    have hs := (norm_sub_le (X^3-U^3) (Y^3-V^3)).trans (add_le_add (hPow 2) (hPow' 2))
    norm_num at hs
    nlinarith only [hs,mul_nonneg (sq_nonneg r) hh]
  · unfold crossoverCompactAngularDevQuartic
    rw [← smul_sub,show X^4+Y^4-(U^4+V^4)=(X^4-U^4)+(Y^4-V^4) by abel,
      norm_smul,norm_div,norm_one,Complex.norm_ofNat]
    have hs := (norm_add_le (X^4-U^4) (Y^4-V^4)).trans (add_le_add (hPow 3) (hPow' 3))
    norm_num at hs
    nlinarith only [hs,mul_nonneg (pow_nonneg hr 3) hh]

set_option maxHeartbeats 6300000 in
theorem norm_crossoverCompactAngularLogQuartic_sub_le (hk : 0<k) {q : ℝ} (hq : 0≤q) (hq' : q≤1)
    (X Y U V : M) {r h : ℝ} (hX : ‖X‖≤r) (hY : ‖Y‖≤r) (hU : ‖U‖≤r) (hV : ‖V‖≤r)
    (hXU : ‖X-U‖≤h) (hYV : ‖Y-V‖≤h) :
    ‖crossoverCompactAngularLogQuartic q X Y-crossoverCompactAngularLogQuartic q U V‖≤20*(k:ℝ)*r^3*h := by
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  let a := ginibreAngularDevLinear X Y
  let a' := ginibreAngularDevLinear U V
  let b := ginibreAngularDevQuadratic X Y
  let b' := ginibreAngularDevQuadratic U V
  let c := ginibreAngularDevCubic X Y
  let c' := ginibreAngularDevCubic U V
  let e := crossoverCompactAngularDevQuartic X Y
  let e' := crossoverCompactAngularDevQuartic U V
  have hr : 0≤r := (norm_nonneg X).trans hX
  obtain ⟨ha,hb,hc⟩ := norm_ginibreAngularDeviation_coefficients_le hk X Y hr hX hY
  obtain ⟨ha',hb',hc'⟩ := norm_ginibreAngularDeviation_coefficients_le hk U V hr hU hV
  obtain ⟨hA,hB,hC,hE⟩ := norm_crossoverAngularDev_sub_le X Y U V hX hY hU hV hXU hYV
  have hA₂ : ‖a^2-a'^2‖≤2*r*h :=
    (norm_crossoverNoncommPow_sub_pow_le ha ha' 1).trans (by norm_num; gcongr)
  have hAA : ‖a^2‖≤r^2 := (norm_pow_le a 2).trans (pow_le_pow_left₀ (norm_nonneg a) ha 2)
  have hAA' : ‖a'^2‖≤r^2 := (norm_pow_le a' 2).trans (pow_le_pow_left₀ (norm_nonneg a') ha' 2)
  have hB₂ : ‖b^2-b'^2‖≤2*r^3*h := by
    refine (norm_crossoverNoncommPow_sub_pow_le hb hb' 1).trans ?_
    refine (mul_le_mul_of_nonneg_left hB (by positivity)).trans_eq ?_
    norm_num
    ring
  have hAC : ‖a*c-a'*c'‖≤2*r^3*h :=
    (norm_matrixMul_sub_le _ _ _ _ hA hc ha' hC).trans_eq (by ring)
  have hCA : ‖c*a-c'*a'‖≤2*r^3*h :=
    (norm_matrixMul_sub_le _ _ _ _ hC ha hc' hA).trans_eq (by ring)
  let P := b^2+(a*c+c*a)
  let P' := b'^2+(a'*c'+c'*a')
  have hP : ‖P-P'‖≤6*r^3*h := by
    have he : P-P'=(b^2-b'^2)+((a*c-a'*c')+(c*a-c'*a')) := by dsimp only [P,P']; abel
    rw [he]
    exact (norm_add_le _ _).trans ((add_le_add hB₂ ((norm_add_le _ _).trans
      (add_le_add hAC hCA))).trans_eq (by ring))
  have hA₂B : ‖a^2*b-a'^2*b'‖≤3*r^3*h :=
    (norm_matrixMul_sub_le _ _ _ _ hA₂ hb hAA' hB).trans_eq (by ring)
  have hBA₂ : ‖b*a^2-b'*a'^2‖≤3*r^3*h :=
    (norm_matrixMul_sub_le _ _ _ _ hB hAA hb' hA₂).trans_eq (by ring)
  have hABA : ‖(a*b)*a-(a'*b')*a'‖≤3*r^3*h := by
    have hAB : ‖a*b-a'*b'‖≤2*r^2*h :=
      (norm_matrixMul_sub_le _ _ _ _ hA hb ha' hB).trans_eq (by ring)
    have hAB' : ‖a'*b'‖≤r*r^2 :=
      (norm_mul_le _ _).trans (mul_le_mul ha' hb' (norm_nonneg _) hr)
    exact (norm_matrixMul_sub_le _ _ _ _ hAB ha hAB' hA).trans_eq (by ring)
  let Q := a^2*b+(a*b)*a+b*a^2
  let Q' := a'^2*b'+(a'*b')*a'+b'*a'^2
  have hQ : ‖Q-Q'‖≤9*r^3*h := by
    have he : Q-Q'=(a^2*b-a'^2*b')+((a*b)*a-(a'*b')*a')+(b*a^2-b'*a'^2) := by
      dsimp only [Q,Q']; abel
    rw [he]
    exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
      (add_le_add hA₂B hABA)) hBA₂).trans_eq (by ring))
  have hA₄ : ‖a^4-a'^4‖≤4*r^3*h := by
    refine (norm_crossoverNoncommPow_sub_pow_le ha ha' 3).trans ?_
    exact (mul_le_mul_of_nonneg_left hA (by positivity)).trans_eq (by norm_num)
  have he : crossoverCompactAngularLogQuartic q X Y-crossoverCompactAngularLogQuartic q U V=
      (1-(q:ℂ))*(e-e').trace+((q:ℂ)-1/2)*(P-P').trace+
        (1/3-(q:ℂ))*(Q-Q').trace+((q:ℂ)-1/4)*(a^4-a'^4).trace := by
    simp only [crossoverCompactAngularLogQuartic,a,a',b,b',c,c',e,e',P,P',Q,Q',Matrix.trace_sub]
    ring
  obtain ⟨hC₁,hC₂,hC₃,hC₄⟩ := norm_crossoverCompactLogCoefficients_le_one hq hq'
  have hW (u : ℂ) (hu : ‖u‖≤1) (R : M) {M₀ : ℝ} (hR : ‖R‖≤M₀) :
      ‖u*R.trace‖≤(k:ℝ)*M₀ := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans
      ((norm_trace_le_card_mul_ginibreMatrixOperatorNorm R).trans
        (mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg _)))
  rw [he]
  have h₁ := hW _ hC₁ _ hE
  have h₂ := hW _ hC₂ _ hP
  have h₃ := hW _ hC₃ _ hQ
  have h₄ := hW _ hC₄ _ hA₄
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)) h₄).trans_eq (by ring))

end NHBandPoisson
