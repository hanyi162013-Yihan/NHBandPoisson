module

public import NHBandPoisson.CrossoverRankOneMixedRegularExpectation
public import NHBandPoisson.CrossoverRankOneRadialNormalization

/-! The exact radial product and the test-energy winding weight can
be included in the integrated regular determinant estimate. -/

@[expose] public noncomputable section

open MeasureTheory Polynomial
open scoped BigOperators

namespace NHBandPoisson

set_option maxHeartbeats 2900000 in
theorem exists_integral_norm_crossoverRankOneMixedRegular_winding_le
    {δ T : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hT : 0<T) :
    ∃ ρ₀ d₀ r A B C : ℝ, 0<ρ₀ ∧ 0<d₀ ∧ 0<r ∧ r<1 ∧
      0<A ∧ 0<B ∧ 0<C ∧ ∃ N : ℕ, ∀ k≥N,
      ∀ l : ℕ, 3≤l+1 → ((l+1:ℕ):ℝ)/((k+1:ℕ):ℝ)≤T →
      ∀ a z : ℂ, δ≤1-‖a‖^2 → δ≤1-‖z‖^2 → |‖z‖^2-‖a‖^2|≤d₀ →
      ∀ m : ℤ, ∀ ρ : ℝ, 0<ρ → ρ≤ρ₀ →
      let L := ((l+1:ℕ):ℝ)
      let W := ((k+1:ℕ):ℝ)
      let ν := crossoverGaussianBlockLaw (l+1)
      let P := crossoverRankOneMixedReferencePolynomial (l:=l) ρ k a z m
      let R (v : (Fin (l+1)→ℝ) × (Fin (l+1)→ℝ)) :=
        crossoverRankOneRegularRadialRatio k (‖z‖^2) (crossoverRankOneMixedReferenceAngular k z m v)
      Integrable (fun v ↦ (P v).eval 1*R v) (ν.prod ν) ∧
        crossoverRankOneReferenceWindingWeight (‖z‖^2) W (l+1) m*
          (∫ v,‖(P v).eval 1*R v‖ ∂ν.prod ν)≤
        A*Real.exp (C*L*(|‖z‖^2-‖a‖^2|+r^(k+1))+B*L*‖z-a‖)*
          crossoverGaussianWindingWeight (3*T/δ) m := by
  obtain ⟨ρ₁,d₀,r₁,A₁,B,C₁,D,hρ₁,hd₀,hr₁,hr₁',hA₁,hB,hC₁,hD,N₁,H₁⟩ :=
    exists_integral_norm_crossoverRankOneMixedReferencePolynomial_eval_le hδ hδ₁ hT
  obtain ⟨η,r₂,C₂,hη,hr₂,hr₂',hC₂,N₂,H₂⟩ :=
    exists_crossoverRankOneRadialProduct_regular (sub_nonneg.mpr hδ₁) (sub_lt_self _ hδ)
  let ρ₀ := min ρ₁ (min (η/2) (Real.sqrt (δ/(12*D))))
  let r := max r₁ r₂
  let A := A₁*Real.exp (D*T)
  let C := C₁+C₂
  obtain ⟨N₃,hN₃⟩ := exists_nat_gt (12*D/δ)
  have hρ₀ : 0<ρ₀ := lt_min hρ₁ (lt_min (half_pos hη) (Real.sqrt_pos.mpr (by positivity)))
  refine ⟨ρ₀,d₀,r,A,B,C,hρ₀,hd₀,lt_max_of_lt_left hr₁,max_lt hr₁' hr₂',
    mul_pos hA₁ (Real.exp_pos _),hB,add_pos hC₁ hC₂,max (max N₁ N₂) N₃,?_⟩
  intro k hk l hl hTime a z ha hz hGap m ρ hρ hCut L W ν P R
  let Ω := (Fin (l+1)→ℝ) × (Fin (l+1)→ℝ)
  let μ := ν.prod ν
  let d := crossoverRankOneWindingMean (l+1) m
  let U := Real.exp (C₂*L*r₂^(k+1))
  let E := L/W+W*L*d^4+L*d^2
  let F := C*L*(|‖z‖^2-‖a‖^2|+r^(k+1))+B*L*‖z-a‖
  let w := crossoverRankOneReferenceWindingWeight (‖z‖^2) W (l+1) m
  have hk12 : max N₁ N₂≤k := (le_max_left _ _).trans hk
  have hqz : ‖z‖^2≤1-δ := by linarith only [hz]
  have hW : 0<W := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hRad (v : Ω) (hv : v∈crossoverRankOneMixedRegularChartReference ρ k a z m) : ‖R v‖≤U := by
    let y := crossoverRankOneMixedReferenceAngular k z m v
    have hY (i : Fin (l+1)) : |y i|≤ρ :=
      (le_add_of_nonneg_left (abs_nonneg _)).trans (hv i)
    have hη' : ρ≤η/2 := hCut.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hSize (i : Fin (l+1)) : |y ((finRotate (l+1)).symm i)|+|y i|≤η := by
      linarith only [hY i,hY ((finRotate (l+1)).symm i),hη']
    have h := H₂ k ((le_max_right _ _).trans hk12) (sq_nonneg ‖z‖) hqz
      (fun i ↦ y ((finRotate (l+1)).symm i)) y hSize
    have hR : ‖R v-1‖≤U-1 := by
      simp only [Fintype.card_fin] at h
      exact h.trans_eq (by unfold U; congr 1; congr 1; ring)
    have hR₁ := norm_add_le (R v-1) (1:ℂ)
    rw [sub_add_cancel,norm_one] at hR₁
    exact hR₁.trans ((add_le_add hR le_rfl).trans_eq (sub_add_cancel _ _))
  have hZero (v : Ω) (hv : v∉crossoverRankOneMixedRegularChartReference ρ k a z m) : P v=0 := by
    simp only [P,crossoverRankOneMixedReferencePolynomial,crossoverRankOneMixedCutLikelihood,
      Set.indicator_of_notMem hv,Polynomial.C_0,zero_mul]
  obtain ⟨hI,hB₁⟩ := H₁ k ((le_max_left _ _).trans hk12) l hl hTime a z ha hz hGap m ρ hρ
    (hCut.trans (min_le_left _ _))
  have hPR : ∀ v, ‖(P v).eval 1*R v‖≤‖(P v).eval 1‖*U := by
    intro v
    by_cases hv : v∈crossoverRankOneMixedRegularChartReference ρ k a z m
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hRad v hv) (norm_nonneg _)
    · rw [hZero v hv,Polynomial.eval_zero,zero_mul,norm_zero,zero_mul]
  have hRMeas : Measurable R :=
    (measurable_crossoverRankOneRegularRadialRatio _ _).comp
      (measurable_crossoverRankOneMixedReferenceAngular k z m)
  have hIR : Integrable (fun v ↦ (P v).eval 1*R v) μ :=
    (hI.norm.mul_const U).mono' (hI.aestronglyMeasurable.mul hRMeas.aestronglyMeasurable)
      (ae_of_all _ hPR)
  refine ⟨hIR,?_⟩
  by_cases hd : |d|≤ρ
  · have hSmall : D*d^2≤δ/12 := by
      have hCut' : ρ≤Real.sqrt (δ/(12*D)) :=
        hCut.trans ((min_le_right _ _).trans (min_le_right _ _))
      have hh := pow_le_pow_left₀ (abs_nonneg d) (hd.trans hCut') 2
      rw [sq_abs,Real.sq_sqrt (show 0≤δ/(12*D) by positivity)] at hh
      refine (mul_le_mul_of_nonneg_left hh hD.le).trans_eq ?_
      field_simp [hD.ne']
    have hWide : D≤(δ/12)*W := by
      have h := hN₃.le.trans ((Nat.cast_le.mpr ((le_max_right _ _).trans hk)).trans
        (Nat.cast_le.mpr (Nat.le_succ k)))
      have h' := (div_le_iff₀ hδ).mp h
      linarith only [h']
    have hWind : w*Real.exp (D*E)≤Real.exp (D*T)*crossoverGaussianWindingWeight (3*T/δ) m :=
      crossoverRankOneReferenceWindingWeight_mul_exp_cost_le m hW hT hδ hD.le hz hTime hSmall hWide
    have hBd : (∫ v,‖(P v).eval 1*R v‖ ∂μ)≤(A₁*Real.exp F)*Real.exp (D*E) := by
      refine (integral_mono hIR.norm (hI.norm.mul_const U) hPR).trans ?_
      rw [integral_mul_const]
      refine (mul_le_mul_of_nonneg_right hB₁ (Real.exp_nonneg _)).trans ?_
      change (A₁*Real.exp (C₁*L*(|‖z‖^2-‖a‖^2|+r₁^(k+1))+B*L*‖z-a‖+D*E))*
        Real.exp (C₂*L*r₂^(k+1))≤(A₁*Real.exp F)*Real.exp (D*E)
      simp only [mul_assoc,← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ hA₁.le
      apply Real.exp_le_exp.mpr
      have hr₁w : r₁^(k+1)≤r^(k+1) := pow_le_pow_left₀ hr₁.le (le_max_left _ _) _
      have hr₂w : r₂^(k+1)≤r^(k+1) := pow_le_pow_left₀ hr₂.le (le_max_right _ _) _
      have h1 := mul_le_mul_of_nonneg_left hr₁w (show 0≤C₁*L by positivity)
      have h2 := mul_le_mul_of_nonneg_left hr₂w (show 0≤C₂*L by positivity)
      unfold F C
      nlinarith only [h1,h2,mul_nonneg (show 0≤C₂*L by positivity) (abs_nonneg (‖z‖^2-‖a‖^2))]
    change w*(∫ v,‖(P v).eval 1*R v‖ ∂μ)≤_
    refine (mul_le_mul_of_nonneg_left hBd (Real.exp_nonneg _)).trans ?_
    calc
      _ = (A₁*Real.exp F)*(w*Real.exp (D*E)) := by
        change w*((A₁*Real.exp F)*Real.exp (D*E))=_
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hWind (by positivity)).trans_eq (by unfold A F; ring)
  · have hNone (v : Ω) : v∉crossoverRankOneMixedRegularChartReference ρ k a z m := by
      intro hv
      have hy (i : Fin (l+1)) : |crossoverRankOneMixedReferenceAngular k z m v i|≤ρ :=
        (le_add_of_nonneg_left (abs_nonneg _)).trans (hv i)
      exact hd (abs_crossoverPinnedShift_le_of_chart v.2 hy)
    have hI₀ (v : Ω) : ‖(P v).eval 1*R v‖=0 := by
      rw [hZero v (hNone v),Polynomial.eval_zero,zero_mul,norm_zero]
    simp_rw [hI₀,integral_zero,mul_zero]
    unfold crossoverGaussianWindingWeight
    positivity

end NHBandPoisson
