module

public import NHBandPoisson.CrossoverPinnedScalarQuarticLimit
public import NHBandPoisson.CrossoverFilteredGaussianMoment

/-! A common small shift of the Gaussian fields, such as the fixed
winding correction, does not change the quartic limit. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace NHBandPoisson

theorem abs_prod_four_component_shift_sub_le (u v : Fin 4 → ℝ) {r ε : ℝ}
    (hr : 0 ≤ r) (hu : ∀ j, |u j| ≤ r) (hε : ε ≤ r) (hv : ∀ j, |v j| ≤ ε) :
    |(∏ j, (u j+v j))-(∏ j, u j)| ≤ 32 * ε * r^3 := by
  have h (j : Fin 4) : |u j+v j| ≤ 2*r :=
    (abs_add_le _ _).trans (by linarith only [hu j,(hv j).trans hε])
  have h' (j : Fin 4) : |u j| ≤ 2*r := (hu j).trans (by linarith only [hr])
  have hprod {a b c : ℝ} (ha : |a|≤2*r) (hb : |b|≤2*r) (hc : |c|≤2*r) :
      |a*b*c|≤(2*r)^3 := by
    rw [abs_mul,abs_mul,pow_succ,pow_two]
    exact mul_le_mul (mul_le_mul ha hb (abs_nonneg _) (by positivity)) hc (abs_nonneg _) (by positivity)
  let a := (u 1+v 1)*(u 2+v 2)*(u 3+v 3)
  let b := u 0*(u 2+v 2)*(u 3+v 3)
  let c := u 0*u 1*(u 3+v 3)
  let d := u 0*u 1*u 2
  have hEq : (∏ j, (u j+v j))-(∏ j, u j) = v 0*a+v 1*b+v 2*c+v 3*d := by
    simp only [Fin.prod_univ_succ,Finset.univ_eq_empty,Finset.prod_empty]
    change (u 0+v 0)*((u 1+v 1)*((u 2+v 2)*((u 3+v 3)*1)))-u 0*(u 1*(u 2*(u 3*1))) = _
    unfold a b c d
    ring
  have hA : |a|≤(2*r)^3 := hprod (h 1) (h 2) (h 3)
  have hB : |b|≤(2*r)^3 := hprod (h' 0) (h 2) (h 3)
  have hC : |c|≤(2*r)^3 := hprod (h' 0) (h' 1) (h 3)
  have hD : |d|≤(2*r)^3 := hprod (h' 0) (h' 1) (h' 2)
  rw [hEq]
  calc
    _ ≤ |v 0*a|+|v 1*b|+|v 2*c|+|v 3*d| :=
      (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    _ ≤ ε*(2*r)^3+ε*(2*r)^3+ε*(2*r)^3+ε*(2*r)^3 := by
      simp only [abs_mul]
      exact add_le_add (add_le_add (add_le_add
        (mul_le_mul (hv 0) hA (abs_nonneg _) ((abs_nonneg _).trans (hv 0)))
        (mul_le_mul (hv 1) hB (abs_nonneg _) ((abs_nonneg _).trans (hv 1))))
        (mul_le_mul (hv 2) hC (abs_nonneg _) ((abs_nonneg _).trans (hv 2))))
        (mul_le_mul (hv 3) hD (abs_nonneg _) ((abs_nonneg _).trans (hv 3)))
    _ = _ := by ring

private theorem abs_prod_four_shift_sub_le (u : Fin 4 → ℝ) {r t : ℝ}
    (hr : 0 ≤ r) (hu : ∀ j, |u j| ≤ r) (ht : |t| ≤ r) :
    |(∏ j, (u j+t))-(∏ j, u j)| ≤ 32 * |t| * r^3 :=
  abs_prod_four_component_shift_sub_le u (fun _ ↦ t) hr hu ht (fun _ ↦ le_rfl)

theorem abs_crossoverScalarActionQuartic_shift_sub_le {I : Type*} [Fintype I] [DecidableEq I]
    (e : Equiv.Perm I) (u : I → ℝ) (i : I) {q : ℝ} (hq : 0≤q) (hq' : q≤1) (t : ℝ) :
    |crossoverScalarActionQuartic q (u (e i)+t) (u i+t) - crossoverScalarActionQuartic q (u (e i)) (u i)|
      ≤ 32 * |t| * (|u (e i)|^3+|u i|^3+|t|^3) := by
  let r := max |u (e i)| (max |u i| |t|)
  have hr : 0≤r := (abs_nonneg _).trans (le_max_left _ _)
  have ht : |t|≤r := (le_max_right _ _).trans (le_max_right _ _)
  have hr₃ : r^3 ≤ |u (e i)|^3+|u i|^3+|t|^3 := by
    unfold r
    calc
      _ = max (|u (e i)|^3) (max (|u i|^3) (|t|^3)) := by
        rw [← Real.rpow_natCast,Real.rpow_max (abs_nonneg _) (by positivity) (by norm_num),
          Real.rpow_max (abs_nonneg _) (abs_nonneg _) (by norm_num)]
        simp only [Real.rpow_natCast]
      _ ≤ _ := by
        have h₁ : 0 ≤ |u (e i)|^3 := by positivity
        have h₂ : 0 ≤ |u i|^3 := by positivity
        have h₃ : 0 ≤ |t|^3 := by positivity
        exact max_le (by linarith only [h₂,h₃]) (max_le (by linarith only [h₁,h₃]) (by linarith only [h₁,h₂]))
  have hLag (k : Fin 5) (j : Fin 4) :
      |u ((e^(crossoverScalarQuarticLags k j)) i)| ≤ r := by
    fin_cases k <;> fin_cases j <;>
      simp only [crossoverScalarQuarticLags,Matrix.cons_val_zero,Matrix.cons_val_succ,pow_zero,pow_one,Equiv.Perm.one_apply]
    all_goals first | exact le_max_left _ _ | exact (le_max_left _ _).trans (le_max_right _ _)
  let c := crossoverScalarQuarticCoefficients q
  let v (k : Fin 5) (j : Fin 4) := u ((e^(crossoverScalarQuarticLags k j)) i)
  let D (k : Fin 5) := (∏ j, (v k j+t))-(∏ j, v k j)
  rw [crossoverScalarActionQuartic_eq_lag_polynomial e q (fun j ↦ u j+t),
    crossoverScalarActionQuartic_eq_lag_polynomial e q u,← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  change |∑ k, c k*D k| ≤ _
  calc
    _ ≤ ∑ k, |c k*D k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, |c k| * (32 * |t| * r^3) := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_prod_four_shift_sub_le (v k) hr (hLag k) ht) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      refine (mul_le_mul_of_nonneg_right (sum_abs_crossoverScalarQuarticCoefficients_le hq hq')
        (by positivity)).trans ?_
      rw [one_mul]
      exact mul_le_mul_of_nonneg_left hr₃ (by positivity)

theorem integrable_and_integral_abs_crossoverScalarQuarticShift_le {I : Type*} [Fintype I] [DecidableEq I]
    (e : Equiv.Perm I) (S : Finset ℕ) (w : ℕ → ℝ) {q : ℝ} (hq : 0≤q) (hq' : q≤1) (t : ℝ) :
    let u (x : I → ℝ) := crossoverFilteredInnovation e S w x
    Integrable (fun x : I → ℝ ↦ |∑ i, (crossoverScalarActionQuartic q (u x (e i)+t) (u x i+t) -
      crossoverScalarActionQuartic q (u x (e i)) (u x i))|) (Measure.pi (fun _ : I ↦ gaussianReal 0 1)) ∧
    (∫ x : I → ℝ, |∑ i, (crossoverScalarActionQuartic q (u x (e i)+t) (u x i+t) -
      crossoverScalarActionQuartic q (u x (e i)) (u x i))| ∂Measure.pi (fun _ : I ↦ gaussianReal 0 1)) ≤
      (Fintype.card I:ℝ) * (32 * |t| * (2*((∑ j ∈ S, |w j|)^3*crossoverStdGaussianAbsMoment 3)+|t|^3)) := by
  intro u
  let μ := Measure.pi (fun _ : I ↦ gaussianReal 0 1)
  let D (i : I) (x : I → ℝ) :=
    crossoverScalarActionQuartic q (u x (e i)+t) (u x i+t)-crossoverScalarActionQuartic q (u x (e i)) (u x i)
  let H (i : I) (x : I → ℝ) := 32 * |t| * (|u x (e i)|^3+|u x i|^3+|t|^3)
  let M := (∑ j ∈ S, |w j|)^3*crossoverStdGaussianAbsMoment 3
  have hD (i : I) (x : I → ℝ) : |D i x|≤H i x :=
    abs_crossoverScalarActionQuartic_shift_sub_le e (u x) i hq hq' t
  have hU (i : I) : Measurable (fun x : I → ℝ ↦ u x i) :=
    Finset.measurable_fun_sum _ fun _ _ ↦ (measurable_pi_apply _).const_mul _
  have hM (i : I) : Integrable (fun x ↦ |u x i|^3) μ ∧ (∫ x, |u x i|^3 ∂μ)≤M :=
    integral_abs_pow_crossoverFilteredInnovation_le e S w i (by decide)
  have hHI (i : I) : Integrable (H i) μ :=
    (((hM (e i)).1.add (hM i).1).add (integrable_const _)).const_mul _
  have hHM (i : I) : (∫ x, H i x ∂μ)≤32 * |t| * (2*M+|t|^3) := by
    have hAdd := integral_add ((hM (e i)).1.add (hM i).1) (integrable_const (μ:=μ) (|t|^3))
    simp only [Pi.add_apply] at hAdd
    unfold H
    rw [integral_const_mul,hAdd,
      integral_add (hM (e i)).1 (hM i).1,integral_const,probReal_univ,one_smul]
    exact mul_le_mul_of_nonneg_left (by linarith only [(hM (e i)).2,(hM i).2]) (by positivity)
  have hDM (i : I) : Measurable (D i) := by
    have hU₁ := hU (e i)
    have hU₂ := hU i
    unfold D crossoverScalarActionQuartic
    fun_prop
  have hHI' : Integrable (fun x : I → ℝ ↦ ∑ i, H i x) μ :=
    integrable_finsetSum Finset.univ (fun i _ ↦ hHI i)
  have hGI : Integrable (fun x ↦ |∑ i, D i x|) μ := by
    refine hHI'.mono' ?_ ?_
    · have hm : Measurable (fun x : I → ℝ ↦ ∑ i, D i x) :=
        Finset.measurable_fun_sum Finset.univ (fun i _ ↦ hDM i)
      exact (continuous_abs.measurable.comp hm).aestronglyMeasurable
    · refine ae_of_all _ fun x ↦ ?_
      rw [Real.norm_eq_abs,abs_abs]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hD i x)
  refine ⟨hGI,?_⟩
  change (∫ x, |∑ i, D i x| ∂μ)≤(Fintype.card I:ℝ)*(32 * |t| * (2*M+|t|^3))
  calc
    _ ≤ ∫ x, ∑ i, H i x ∂μ := integral_mono hGI hHI'
      (fun x ↦ (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hD i x))
    _ = ∑ i, (∫ x, H i x ∂μ) := integral_finsetSum _ (fun i _ ↦ hHI i)
    _ ≤ ∑ _ : I, 32 * |t| * (2*M+|t|^3) := Finset.sum_le_sum fun i _ ↦ hHM i
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem integral_abs_crossoverScalarQuarticShift_le {I : Type*} [Fintype I] [DecidableEq I]
    (e : Equiv.Perm I) (S : Finset ℕ) (w : ℕ → ℝ) {q : ℝ} (hq : 0≤q) (hq' : q≤1) (t : ℝ) :
    let u (x : I → ℝ) := crossoverFilteredInnovation e S w x
    (∫ x : I → ℝ, |∑ i, (crossoverScalarActionQuartic q (u x (e i)+t) (u x i+t) -
      crossoverScalarActionQuartic q (u x (e i)) (u x i))| ∂Measure.pi (fun _ : I ↦ gaussianReal 0 1)) ≤
      (Fintype.card I:ℝ) * (32 * |t| * (2*((∑ j ∈ S, |w j|)^3*crossoverStdGaussianAbsMoment 3)+|t|^3)) := by
  exact (integrable_and_integral_abs_crossoverScalarQuarticShift_le e S w hq hq' t).2

def crossoverShiftedPinnedScalarQuarticAverage (q W t : ℝ) {L : ℕ} (x : Fin L → ℝ) : ℝ :=
  let e := (finRotate L).symm
  let w := crossoverPinnedScalarFilter L (crossoverScalarARWeight q L)
  let X := crossoverFilteredInnovation e (Finset.range L) w x
  (∑ i, crossoverScalarActionQuartic q (X (e i)+t) (X i+t))/W

theorem tendsto_crossoverPinnedScalarQuartic_shift_error
    {δ A : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hA : 0≤A)
    (L : ℕ → ℕ) (q W t : ℕ → ℝ)
    (hL : Tendsto L atTop atTop) (hW : Tendsto W atTop atTop)
    (ht : Tendsto t atTop (𝓝 0))
    (hBulk : ∀ᶠ n in atTop, 0≤q n ∧ q n≤1-δ)
    (hAspect : ∀ᶠ n in atTop, (L n:ℝ)/W n≤A) :
    Tendsto (fun n ↦ ∫ x : Fin (L n) → ℝ,
      |crossoverShiftedPinnedScalarQuarticAverage (q n) (W n) (t n) x -
        crossoverPinnedScalarQuarticAverage (q n) (W n) x|
          ∂Measure.pi (fun _ : Fin (L n) ↦ gaussianReal 0 1)) atTop (𝓝 0) := by
  let P := 24/δ^2
  let M := crossoverStdGaussianAbsMoment 3
  have hM : 0≤M := integral_nonneg fun _ ↦ by positivity
  have hUp := (((ht.abs.const_mul 32).mul ((ht.abs.pow 3).const_add (2*(P^3*M)))).const_mul A)
  simp only [abs_zero,zero_pow (by decide : (3:ℕ)≠0),mul_zero,zero_mul] at hUp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUp ?_ ?_
  · exact Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _
  · filter_upwards [hBulk,hL.eventually_gt_atTop 0,hW.eventually_gt_atTop 0,hAspect] with n hB hL₀ hW₀ hAs
    let e := (finRotate (L n)).symm
    let w₀ := crossoverScalarARWeight (q n) (L n)
    let w := crossoverPinnedScalarFilter (L n) w₀
    have hW₀' : (∑ j ∈ Finset.range (L n), |w₀ j|)≤12/δ^2 := by
      simpa only [Nat.Ico_zero_eq_range,pow_zero,mul_one] using
        sum_abs_crossoverScalarARWeight_tail_le hB.1 hδ hδ₁ hB.2 hL₀ (Nat.zero_le (L n))
    have hBound : (∑ j ∈ Finset.range (L n), |w j|)≤P :=
      (sum_abs_crossoverPinnedScalarFilter_le hL₀ w₀).trans
        ((mul_le_mul_of_nonneg_left hW₀' (by norm_num)).trans_eq (by unfold P; ring))
    have h' : q n≤1 := hB.2.trans (by linarith)
    have hInt := integral_abs_crossoverScalarQuarticShift_le e (Finset.range (L n)) w hB.1 h' (t n)
    simp only [Fintype.card_fin] at hInt
    unfold crossoverShiftedPinnedScalarQuarticAverage crossoverPinnedScalarQuarticAverage
    simp only [div_eq_mul_inv,← sub_mul,← Finset.sum_sub_distrib,abs_mul,
      abs_of_nonneg (inv_nonneg.mpr hW₀.le)]
    rw [integral_mul_const]
    refine (mul_le_mul_of_nonneg_right hInt (inv_nonneg.mpr hW₀.le)).trans ?_
    have hU : 32 * |t n| * (2*((∑ j ∈ Finset.range (L n), |w j|)^3*M)+|t n|^3)
        ≤ 32 * |t n| * (2*(P^3*M)+|t n|^3) := by
      gcongr
    calc
      _ ≤ ((L n:ℝ)*(32 * |t n| * (2*(P^3*M)+|t n|^3)))*(W n)⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg _)) (inv_nonneg.mpr hW₀.le)
      _ = ((L n:ℝ)/W n)*(32 * |t n| * (2*(P^3*M)+|t n|^3)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hAs (by unfold M; positivity)

theorem tendsto_crossoverScalarQuarticWindingShift
    {τ : ℝ} (hτ : 0<τ) (L : ℕ → ℕ) (W : ℕ → ℝ) (m : ℤ)
    (hW : Tendsto W atTop atTop) (hAspect : Tendsto (fun n ↦ (L n:ℝ)/W n) atTop (𝓝 τ)) :
    Tendsto (fun n ↦ Real.sqrt (W n)*(2*Real.pi*(m:ℝ)/(L n:ℝ))) atTop (𝓝 0) := by
  have hInv : Tendsto (fun n ↦ W n/(L n:ℝ)) atTop (𝓝 τ⁻¹) := by
    simpa only [inv_div] using hAspect.inv₀ hτ.ne'
  have hS := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hW)
  have hT := ((hInv.mul hS).const_mul (2*Real.pi*(m:ℝ)))
  simp only [mul_zero] at hT
  apply hT.congr'
  filter_upwards [hW.eventually_gt_atTop 0] with n hn
  change (2*Real.pi*(m:ℝ))*(W n/(L n:ℝ)*(Real.sqrt (W n))⁻¹) = _
  let z := Real.sqrt (W n)
  have hz : 0<z := Real.sqrt_pos.mpr hn
  change (2*Real.pi*(m:ℝ))*(W n/(L n:ℝ)*z⁻¹) = z*(2*Real.pi*(m:ℝ)/(L n:ℝ))
  rw [← Real.sq_sqrt hn.le]
  change (2*Real.pi*(m:ℝ))*(z^2/(L n:ℝ)*z⁻¹) = z*(2*Real.pi*(m:ℝ)/(L n:ℝ))
  simp only [div_eq_mul_inv]
  field_simp [hz.ne']

end NHBandPoisson
