module

public import NHBandPoisson.CrossoverScalarQuarticExpansion
public import NHBandPoisson.CrossoverScalarLocalRemainders
public import NHBandPoisson.CrossoverScalarFifthRemainder
public import NHBandPoisson.CrossoverScalarQuadraticLimit

/-! The lower-order angular logarithm in the regular rank-one
chart has a telescoping linear term and a deterministic quadratic
contribution. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology

namespace NHBandPoisson

theorem abs_crossoverScalarActionQuartic_le {q p x r : ℝ}
    (hq : 0≤q) (hq' : q≤1) (hr : 0≤r) (hp : |p|≤r) (hx : |x|≤r) :
    |crossoverScalarActionQuartic q p x|≤r^4 := by
  let u : Fin 2 → ℝ := ![x,p]
  let e : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hE : e 0=1 := Equiv.swap_apply_left _ _
  have hU (i : Fin 2) : |u i|≤r := by
    fin_cases i
    · exact hx
    · exact hp
  have hQ := crossoverScalarActionQuartic_eq_lag_polynomial e q u 0
  rw [hE] at hQ
  change crossoverScalarActionQuartic q p x = _ at hQ
  rw [hQ]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ k, |crossoverScalarQuarticCoefficients q k| * r^4 := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul,Finset.abs_prod]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      calc
        _ ≤ ∏ _ : Fin 4, r :=
          Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ hU _)
        _ = _ := by rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact (mul_le_mul_of_nonneg_right (sum_abs_crossoverScalarQuarticCoefficients_le hq hq') (by positivity)).trans_eq
        (one_mul _)

def crossoverAngularLogQuadraticRemainder (p x : ℝ) : ℂ :=
  Complex.log (crossoverRankOneAngularFactor p x) -
    (Complex.I*((p-x)/3:ℝ)-crossoverScalarActionQuadratic 0 p x)

theorem norm_crossoverAngularLogQuadraticRemainder_le {p x r : ℝ}
    (hr : 0≤r) (hr' : r≤1/4) (hp : |p|≤r) (hx : |x|≤r) :
    ‖crossoverAngularLogQuadraticRemainder p x‖≤1002*r^3 := by
  let A := crossoverRankOneAngularFactor p x
  let U : ℂ := Complex.I*((p-x)/3:ℝ)-crossoverScalarActionQuadratic 0 p x
  let V : ℂ := Complex.I*(crossoverScalarActionCubic 0 p x:ℂ)
  let Q : ℂ := crossoverScalarActionQuartic 0 p x
  have hR : ‖Complex.log A-(U+V+Q)‖≤1000*r^5 := by
    simpa only [A,U,V,Q,Complex.ofReal_zero,zero_mul,add_zero,sub_zero,one_mul] using
      norm_crossoverCompactScalarAction_quartic_error_le (q:=0) le_rfl zero_le_one hr hr' hp hx
  have hV : ‖V‖≤r^3 := by
    simpa only [V,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs] using
      abs_crossoverScalarActionCubic_le (q:=0) le_rfl zero_le_one hr hp hx
  have hQ : ‖Q‖≤r^4 := by
    simpa only [Q,Complex.norm_real,Real.norm_eq_abs] using
      abs_crossoverScalarActionQuartic_le (q:=0) le_rfl zero_le_one hr hp hx
  have h₁ : r≤1 := hr'.trans (by norm_num)
  have h₄ : r^4≤r^3 := pow_le_pow_of_le_one hr h₁ (by decide)
  have h₅ : r^5≤r^3 := pow_le_pow_of_le_one hr h₁ (by decide)
  change ‖Complex.log A-U‖≤_
  rw [show Complex.log A-U=(Complex.log A-(U+V+Q))+V+Q by abel]
  exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hR hV)) hQ)).trans
    (by linarith only [h₄,h₅])

theorem sum_crossoverAngularLogQuadraticRemainder {I : Type*} [Fintype I]
    (e : Equiv.Perm I) (y : I → ℝ) :
    (∑ i, crossoverAngularLogQuadraticRemainder (y (e i)) (y i)) =
      ∑ i, (Complex.log (crossoverRankOneAngularFactor (y (e i)) (y i)) +
        (crossoverScalarActionQuadratic 0 (y (e i)) (y i):ℂ)) := by
  have hZero : (∑ i, (Complex.I*((y (e i)-y i)/3:ℝ)))=0 := by
    simp only [Complex.ofReal_div,Complex.ofReal_sub,← Finset.mul_sum,
      ← Finset.sum_div,Finset.sum_sub_distrib,Equiv.sum_comp e (fun i ↦ (y i:ℂ)),sub_self,zero_div,mul_zero]
  unfold crossoverAngularLogQuadraticRemainder
  simp only [sub_sub_eq_add_sub,add_comm (Complex.I * _),Finset.sum_sub_distrib,hZero,sub_zero]

theorem norm_sum_crossoverAngularLogQuadraticError_le {I : Type*} [Fintype I]
    (e : Equiv.Perm I) (y : I → ℝ) (hy : ∀ i, |y i|≤1/4) :
    ‖∑ i, (Complex.log (crossoverRankOneAngularFactor (y (e i)) (y i)) +
      (crossoverScalarActionQuadratic 0 (y (e i)) (y i):ℂ))‖≤2004*(∑ i, |y i|^3) := by
  rw [← sum_crossoverAngularLogQuadraticRemainder e y]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, 1002*(|y (e i)|^3+|y i|^3) := by
      apply Finset.sum_le_sum
      intro i _
      let r := max |y (e i)| |y i|
      have hR : r^3 ≤ |y (e i)|^3+|y i|^3 := by
        rcases le_total |y (e i)| |y i| with h|h
        · unfold r
          rw [max_eq_right h]
          exact le_add_of_nonneg_left (by positivity)
        · unfold r
          rw [max_eq_left h]
          exact le_add_of_nonneg_right (by positivity)
      exact (norm_crossoverAngularLogQuadraticRemainder_le
        ((abs_nonneg _).trans (le_max_left _ _)) (max_le (hy _) (hy _)) (le_max_left _ _)
        (le_max_right _ _)).trans (mul_le_mul_of_nonneg_left hR (by norm_num))
    _ = _ := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib,Equiv.sum_comp e (fun i ↦ |y i|^3)]
      ring

def crossoverRegularAngularLogError {I : Type*} [Fintype I]
    (e : Equiv.Perm I) (y : I → ℝ) : ℝ :=
  if ∀ i, |y i|≤1/4 then
    ‖∑ i, (Complex.log (crossoverRankOneAngularFactor (y (e i)) (y i)) +
      (crossoverScalarActionQuadratic 0 (y (e i)) (y i):ℂ))‖ else 0

theorem measurable_crossoverRegularAngularLogError {I : Type*} [Fintype I] (e : Equiv.Perm I) :
    Measurable (crossoverRegularAngularLogError e) := by
  let U : Set (I → ℝ) := ⋂ i, {y | |y i|≤1/4}
  let F (y : I → ℝ) :=
    ‖∑ i, (Complex.log (crossoverRankOneAngularFactor (y (e i)) (y i)) +
      (crossoverScalarActionQuadratic 0 (y (e i)) (y i):ℂ))‖
  have hU : MeasurableSet U := MeasurableSet.iInter fun i ↦
    measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply i)) measurable_const
  have hF : Measurable F := by
    unfold F crossoverRankOneAngularFactor crossoverScalarActionQuadratic
    fun_prop
  have hEq : crossoverRegularAngularLogError e = U.indicator F := by
    funext y
    have hi : y ∈ U ↔ ∀ i, |y i|≤1/4 := by simp [U]
    unfold crossoverRegularAngularLogError
    split_ifs with h
    · exact (Set.indicator_of_mem (hi.mpr h) F).symm
    · exact (Set.indicator_of_notMem (fun hy ↦ h (hi.mp hy)) F).symm
  rw [hEq]
  exact hF.indicator hU

theorem integrable_and_integral_crossoverRegularAngularLogError_le {I : Type*} [Fintype I]
    (e : Equiv.Perm I) (S : Finset ℕ) (w : ℕ → ℝ) (s t : ℝ) :
    let X (x : I → ℝ) (i : I) := s*crossoverFilteredInnovation e S w x i+t
    let μ := Measure.pi (fun _ : I ↦ gaussianReal 0 1)
    Integrable (fun x : I → ℝ ↦ crossoverRegularAngularLogError e (X x)) μ ∧
      (∫ x : I → ℝ, crossoverRegularAngularLogError e (X x) ∂μ) ≤
        (2004*(Fintype.card I:ℝ))*((2:ℝ)^3*(|s|^3*(∑ j ∈ S, |w j|)^3*crossoverStdGaussianAbsMoment 3+|t|^3)) := by
  intro X
  intro μ
  let f (i : I) (x : I → ℝ) := |X x i|^3
  let M := (2:ℝ)^3*(|s|^3*(∑ j ∈ S, |w j|)^3*crossoverStdGaussianAbsMoment 3+|t|^3)
  have h (i : I) : Integrable (f i) μ ∧ (∫ x, f i x ∂μ)≤M :=
    integral_abs_pow_crossoverScaledFilteredInnovation_le e S w i (by decide) s t
  have hI : Integrable (fun x ↦ 2004*(∑ i, f i x)) μ :=
    (integrable_finsetSum Finset.univ (fun i _ ↦ (h i).1)).const_mul _
  have hNonneg (x : I → ℝ) : 0≤crossoverRegularAngularLogError e (X x) := by
    unfold crossoverRegularAngularLogError
    split_ifs <;> positivity
  have hBound (x : I → ℝ) : crossoverRegularAngularLogError e (X x)≤2004*(∑ i, f i x) := by
    unfold crossoverRegularAngularLogError
    split_ifs with hRegular
    · exact norm_sum_crossoverAngularLogQuadraticError_le e (X x) hRegular
    · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ by unfold f; positivity)
  have hXm : Measurable X := by
    apply measurable_pi_iff.mpr
    intro i
    have hEval (j : ℕ) : Measurable (fun x : I → ℝ ↦ x ((e^j) i)) := measurable_pi_apply _
    exact ((Finset.measurable_fun_sum S fun j _ ↦ (hEval j).const_mul (w j)).const_mul s).add_const t
  refine ⟨hI.mono' ((measurable_crossoverRegularAngularLogError e).comp hXm).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hNonneg x)]; exact hBound x),?_⟩
  change (∫ x, crossoverRegularAngularLogError e (X x) ∂μ)≤(2004*(Fintype.card I:ℝ))*M
  calc
    _ ≤ ∫ x, 2004*(∑ i, f i x) ∂μ :=
      integral_mono_of_nonneg (ae_of_all _ hNonneg) hI (ae_of_all _ hBound)
    _ = 2004*(∑ i, ∫ x, f i x ∂μ) := by
      rw [integral_const_mul,integral_finsetSum _ (fun i _ ↦ (h i).1)]
    _ ≤ 2004*(∑ _ : I, M) := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ ↦ (h i).2) (by norm_num)
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc]

theorem sum_crossoverScalarQuadratic_winding_scaled {L : ℕ} (w : ℕ → ℝ) (x : Fin L → ℝ)
    {W : ℝ} (hW : 0<W) (t : ℝ) :
    let e := (finRotate L).symm
    let X := crossoverFilteredInnovation e (Finset.range L) w x
    (∑ i, X i)=0 →
    let y (i : Fin L) := (Real.sqrt W)⁻¹*X i+t
    (∑ i, crossoverScalarActionQuadratic 0 (y (e i)) (y i)) =
      crossoverScalarQuadraticAverage w (2/9) (1/9) W x + (L:ℝ)*t^2/3 := by
  intro e X hX y
  let s := (Real.sqrt W)⁻¹
  have hExpand (i : Fin L) :
      crossoverScalarActionQuadratic 0 (y (e i)) (y i) =
        s^2*(1/9*(X (e i))^2+1/9*(X i)^2+1/9*X (e i)*X i) +
          (s*t/3)*(X (e i)+X i)+t^2/3 := by
    unfold crossoverScalarActionQuadratic y s
    ring
  simp only [hExpand,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum,
    Equiv.sum_comp e (fun i ↦ (X i)^2),Equiv.sum_comp e X,hX,add_zero,mul_zero,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold crossoverScalarQuadraticAverage
  simp only [Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
  change s^2*(1/9*(∑ i, (X i)^2)+1/9*(∑ i, (X i)^2)+
    1/9*(∑ i, X (e i)*X i))+(L:ℝ)*(t^2/3) =
    (2/9*(∑ i, (X i)^2)+1/9*(∑ i, X (e i)*X i))/W+(L:ℝ)*t^2/3
  rw [show s^2=W⁻¹ by simp only [s,inv_pow,Real.sq_sqrt hW.le]]
  ring

theorem sum_crossoverPinnedScalarInnovation_eq_zero {L : ℕ} (hL : 0<L)
    (w : ℕ → ℝ) (x : Fin L → ℝ) :
    (∑ i, crossoverFilteredInnovation (finRotate L).symm (Finset.range L)
      (crossoverPinnedScalarFilter L w) x i)=0 := by
  let X := crossoverFilteredInnovation (finRotate L).symm (Finset.range L) w x
  simp_rw [crossoverFilteredInnovation_pinned_eq w x,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change (∑ i, X i)-(L:ℝ)*((∑ i, X i)/(L:ℝ))=0
  field_simp [Nat.cast_ne_zero.mpr hL.ne']
  simp

theorem tendsto_crossoverRegularAngularLogError
    (L : ℕ → ℕ) (W t : ℕ → ℝ) (w : ℕ → ℕ → ℝ) {A B D : ℝ}
    (hW : Tendsto W atTop atTop) (hA : 0≤A) (hB : 0≤B) (hD : 0≤D)
    (hAspect : ∀ᶠ n in atTop, (L n:ℝ)≤A*W n)
    (hWts : ∀ᶠ n in atTop, (∑ j ∈ Finset.range (L n), |w n j|)≤B)
    (hShift : ∀ᶠ n in atTop, |t n|≤D/Real.sqrt (W n)) :
    let e (n : ℕ) := (finRotate (L n)).symm
    let y (n : ℕ) (x : Fin (L n) → ℝ) (i : Fin (L n)) :=
      (Real.sqrt (W n))⁻¹*crossoverFilteredInnovation (e n) (Finset.range (L n)) (w n) x i+t n
    Tendsto (fun n ↦ ∫ x : Fin (L n) → ℝ, crossoverRegularAngularLogError (e n) (y n x)
      ∂Measure.pi (fun _ : Fin (L n) ↦ gaussianReal 0 1)) atTop (𝓝 0) := by
  intro e y
  let M := crossoverStdGaussianAbsMoment 3
  let C := 2004*8*(B^3*M+D^3)
  have hM : 0≤M := integral_nonneg fun _ ↦ by positivity
  have hC : 0≤C := by unfold C; positivity
  have hUp := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hW)).const_mul (A*C)
  rw [mul_zero] at hUp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUp ?_ ?_
  · exact Eventually.of_forall fun n ↦ integral_nonneg fun x ↦ by unfold crossoverRegularAngularLogError; split_ifs <;> positivity
  · filter_upwards [hW.eventually_gt_atTop 0,hAspect,hWts,hShift] with n hW₀ hL hP ht
    let z := Real.sqrt (W n)
    let P := ∑ j ∈ Finset.range (L n), |w n j|
    have hz : 0<z := Real.sqrt_pos.mpr hW₀
    have hP₀ : 0≤P := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have h₁ : (z⁻¹)^3*P^3*M ≤ (z⁻¹)^3*B^3*M :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hP₀ hP _)
        (pow_nonneg (inv_nonneg.mpr hz.le) _)) hM
    have h₂ : |t n|^3≤(D/z)^3 := pow_le_pow_left₀ (abs_nonneg _) ht _
    have hInt := (integrable_and_integral_crossoverRegularAngularLogError_le (e n)
      (Finset.range (L n)) (w n) z⁻¹ (t n)).2
    simp only [Fintype.card_fin,abs_of_nonneg (inv_nonneg.mpr hz.le)] at hInt
    refine hInt.trans ?_
    change (2004*(L n:ℝ))*((2:ℝ)^3*((z⁻¹)^3*P^3*M+|t n|^3)) ≤ A*C*z⁻¹
    calc
      _ ≤ (2004*(L n:ℝ))*((2:ℝ)^3*((z⁻¹)^3*B^3*M+(D/z)^3)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num)) (by positivity)
      _ = (L n:ℝ)*(C/z^3) := by unfold C; simp only [div_eq_mul_inv,mul_pow,inv_pow]; ring
      _ ≤ (A*W n)*(C/z^3) := mul_le_mul_of_nonneg_right hL (by positivity)
      _ = A*C*z⁻¹ := by
        rw [← Real.sq_sqrt hW₀.le]
        change A*z^2*(C/z^3)=A*C*z⁻¹
        field_simp [hz.ne']

end NHBandPoisson
