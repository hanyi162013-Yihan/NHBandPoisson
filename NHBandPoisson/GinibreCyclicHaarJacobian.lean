module

public import NHBandPoisson.GinibreCyclicCoordinateJacobianBound
public import NHBandPoisson.GinibreExponentialHaarMeasure

/-! Product Haar volume adds a quadratic correction to the cyclic Jacobian. -/

@[expose] public noncomputable section

open Matrix Set
open scoped BigOperators Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "I" => Fin k × Fin k
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "V" => (I → ℝ)

def ginibreAngularProductChartDensity {J : Type*} [Fintype J] (x : J × I → ℝ) : ℝ :=
  ∏ i : J, ginibreExponentialChartDensity (ginibreAngularCoordinateSlice k i x)

private theorem ginibreAngularCoordinateSlice_readout {J : Type*} [Fintype J]
    (x : J × I → ℝ) (i : J) :
    ginibreAngularCoordinateSlice k i x =
      ginibreHermitianCoordinateReadout k (ginibreCyclicCoordinateMatrix x i) :=
  (ginibreHermitianCoordinateReadout_leftInverse k _).symm

private theorem ginibreAngularCoordinateSlice_transfer {J : Type*} [Fintype J]
    (prev : J ≃ J) (β₀ β₁ : ℝ) (x : J × I → ℝ) (i : J) :
    ginibreAngularCoordinateSlice k i (ginibreCyclicCoordinateTransfer prev β₀ β₁ x) =
      ginibreHermitianCoordinateReadout k
        (ginibreCyclicIncrementTransfer prev β₀ β₁ (ginibreCyclicCoordinateMatrix x) i) := by
  funext a
  rfl

private theorem ginibreMatrixOperatorNorm_nonneg_local (X : M) :
    0≤ginibreMatrixOperatorNorm X :=
  norm_nonneg X

open scoped Matrix.Norms.Elementwise in
theorem norm_ginibreHermitianCoordinateReadout_le_operator (X : M) :
    ‖ginibreHermitianCoordinateReadout k X‖≤ginibreMatrixOperatorNorm X := by
  refine (pi_norm_le_iff_of_nonneg (ginibreMatrixOperatorNorm_nonneg_local X)).mpr fun i ↦ ?_
  rw [ginibreHermitianCoordinateReadout_apply,Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans ((norm_le_pi_norm (ginibreComplexHermitianReadout X) i).trans
    ((norm_ginibreComplexHermitianReadout_le X).trans (norm_le_ginibreMatrixOperatorNorm X)))

theorem exists_ginibreCyclicHaarDensityRatio_formula (hk : 0<k) {qMax : ℝ}
    (hqMax₀ : 0≤qMax) (hqMax₁ : qMax<1) :
    ∃ C δ : ℝ, 0<C ∧ 0<δ ∧ ∀ l : ℕ, ∀ q ∈ Icc (0:ℝ) qMax, ∀ x : Fin (l+1) × I → ℝ,
      (∀ i, ‖ginibreCyclicCoordinateMatrix x i‖≤δ) →
      let ξ := ginibreCyclicCoordinateMatrix x
      let prev := (finRotate (l+1)).symm
      let β₀ := ginibreAngularIncrementWeight q
      let β₁ := 1-β₀
      let y := ginibreCyclicCoordinateTransfer prev β₀ β₁ x
      ∃ ε : ℝ, |ε|≤C*∑ i, ginibreHilbertSchmidtSq (ξ i) ∧
        0<ginibreAngularProductChartDensity x ∧ 0<ginibreAngularProductChartDensity y ∧
        ginibreAngularProductChartDensity y / ginibreAngularProductChartDensity x=Real.exp ε := by
  obtain ⟨C,r,hC,hr,hDensity⟩ := exists_abs_log_ginibreExponentialChartDensity_sub_le_sq k
  obtain ⟨K,d,hK,hd,hError⟩ := exists_norm_ginibreCyclicIncrementTransfer_sub_linear_le (k:=k) hk hqMax₀ hqMax₁
  obtain ⟨B,hB,hWeight⟩ := exists_ginibreAngularIncrementWeight_abs_bound hqMax₀ hqMax₁
  let A : ℝ := 1
  let H := A*(B+K)
  have hA : 1≤A := le_rfl
  have hH : 0<H := by dsimp only [H]; positivity
  let δ := min d (min 1 (r/(4*(A+H))))
  have hδ : 0<δ := by
    dsimp only [δ]
    exact lt_min hd (lt_min zero_lt_one (by positivity))
  refine ⟨C*(A^2+4*H^2)*(k:ℝ)^2,δ,by positivity,hδ,fun l q hq x hx ↦ ?_⟩
  let ξ := ginibreCyclicCoordinateMatrix x
  let prev := (finRotate (l+1)).symm
  let β₀ := ginibreAngularIncrementWeight q
  let β₁ := 1-β₀
  let y := ginibreCyclicCoordinateTransfer prev β₀ β₁ x
  let ζ := ginibreCyclicIncrementTransfer prev β₀ β₁ ξ
  let v (i : Fin (l+1)) := ginibreAngularCoordinateSlice k i x
  let w (i : Fin (l+1)) := ginibreAngularCoordinateSlice k i y
  let D := @ginibreExponentialChartDensity k
  have hA' (X : M) : ‖ginibreHermitianCoordinateReadout k X‖≤A*‖X‖ := by
    change ‖ginibreHermitianCoordinateReadout k X‖≤1*ginibreMatrixOperatorNorm X
    rw [one_mul]
    exact norm_ginibreHermitianCoordinateReadout_le_operator X
  have hv (i : Fin (l+1)) : ‖v i‖≤A*‖ξ i‖ := by
    dsimp only [v,ξ]
    rw [ginibreAngularCoordinateSlice_readout]
    exact hA' _
  have hδ1 : δ≤1 := (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨hβ₀,hβ₁⟩ := hWeight q hq
  have hζ (i : Fin (l+1)) : ‖ζ i‖≤(B+K)*(‖ξ (prev i)‖+‖ξ i‖) := by
    let u := ‖ξ (prev i)‖
    let v := ‖ξ i‖
    have hu : u≤1 := (hx _).trans hδ1
    have hv : v≤1 := (hx _).trans hδ1
    have hh := hError q hq (ξ (prev i)) (ξ i)
      ((hx _).trans (min_le_left _ _)) ((hx _).trans (min_le_left _ _))
    let Z := β₀ • ξ (prev i)+β₁ • ξ i
    have hErr : ‖ζ i-Z‖≤K*(u^2+v^2) := hh
    have hLin : ‖Z‖≤B*(u+v) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right hβ₀ (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hβ₁ (norm_nonneg _))
    have hPow : u^2+v^2≤u+v := by
      exact add_le_add (by simpa only [pow_two,mul_one] using
        mul_le_mul_of_nonneg_left hu (norm_nonneg (ξ (prev i))))
        (by simpa only [pow_two,mul_one] using mul_le_mul_of_nonneg_left hv (norm_nonneg (ξ i)))
    calc
      _ = ‖ζ i-Z+Z‖ := by rw [sub_add_cancel]
      _ ≤ ‖ζ i-Z‖+‖Z‖ := norm_add_le _ _
      _ ≤ K*(u^2+v^2)+B*(u+v) := add_le_add hErr hLin
      _ ≤ K*(u+v)+B*(u+v) := add_le_add_left (mul_le_mul_of_nonneg_left hPow hK.le) _
      _ = _ := by ring
  have hw (i : Fin (l+1)) : ‖w i‖≤H*(‖ξ (prev i)‖+‖ξ i‖) := by
    dsimp only [w,y]
    rw [ginibreAngularCoordinateSlice_transfer]
    exact (hA' _).trans ((mul_le_mul_of_nonneg_left (hζ i) (by positivity)).trans_eq (by
      dsimp only [H]
      ring))
  have hSmall : δ*(4*(A+H))≤r :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
  have hvSmall (i : Fin (l+1)) : ‖v i‖<r := by
    have h := (hv i).trans (mul_le_mul_of_nonneg_left (hx i) (by positivity))
    nlinarith only [h,hSmall,hr,mul_nonneg hδ.le hH.le,mul_nonneg hδ.le (zero_le_one.trans hA)]
  have hwSmall (i : Fin (l+1)) : ‖w i‖<r := by
    have h := (hw i).trans (mul_le_mul_of_nonneg_left (add_le_add (hx (prev i)) (hx i)) hH.le)
    nlinarith only [h,hSmall,hr,mul_nonneg hδ.le hH.le,mul_nonneg hδ.le (zero_le_one.trans hA)]
  have hLog (i : Fin (l+1)) :
      |Real.log (D (w i))-Real.log (D (v i))|≤C*(‖w i‖^2+‖v i‖^2) := by
    have hv' := (hDensity (v i) (hvSmall i)).2
    have hw' := (hDensity (w i) (hwSmall i)).2
    rw [show Real.log (D (w i))-Real.log (D (v i)) =
      (Real.log (D (w i))-Real.log (D 0))-(Real.log (D (v i))-Real.log (D 0)) by ring]
    exact (abs_sub _ _).trans ((add_le_add hw' hv').trans_eq (by ring))
  have hSumV : (∑ i, ‖v i‖^2)≤A^2*∑ i, ‖ξ i‖^2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      (pow_le_pow_left₀ (norm_nonneg _) (hv i) 2).trans_eq (by ring)
  have hSumW : (∑ i, ‖w i‖^2)≤4*H^2*∑ i, ‖ξ i‖^2 := by
    calc
      _ ≤ ∑ i, (2*H^2)*(‖ξ (prev i)‖^2+‖ξ i‖^2) := by
        apply Finset.sum_le_sum
        intro i _
        have h := pow_le_pow_left₀ (norm_nonneg _) (hw i) 2
        have h' : (‖ξ (prev i)‖+‖ξ i‖)^2≤2*(‖ξ (prev i)‖^2+‖ξ i‖^2) := by
          nlinarith [sq_nonneg (‖ξ (prev i)‖-‖ξ i‖)]
        rw [mul_pow] at h
        exact h.trans ((mul_le_mul_of_nonneg_left h' (sq_nonneg H)).trans_eq (by ring))
      _ = _ := by
        rw [← Finset.mul_sum,Finset.sum_add_distrib,prev.sum_comp (fun i ↦ ‖ξ i‖^2)]
        ring
  have hHS : (∑ i, ‖ξ i‖^2)≤(k:ℝ)^2*∑ i, ginibreHilbertSchmidtSq (ξ i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have h := pow_le_pow_left₀ (show 0≤ginibreMatrixOperatorNorm (ξ i) from norm_nonneg _)
      (ginibreMatrixOperatorNorm_le_hilbertSchmidt (ξ i)) 2
    rwa [mul_pow,Real.sq_sqrt (ginibreHilbertSchmidtSq_nonneg' _)] at h
  have hVpos (i : Fin (l+1)) : 0<D (v i) := (hDensity _ (hvSmall i)).1
  have hWpos (i : Fin (l+1)) : 0<D (w i) := (hDensity _ (hwSmall i)).1
  let ε := ∑ i, (Real.log (D (w i))-Real.log (D (v i)))
  refine ⟨ε,?_,Finset.prod_pos (fun i _ ↦ hVpos i),Finset.prod_pos (fun i _ ↦ hWpos i),?_⟩
  · calc
      _ ≤ ∑ i, |Real.log (D (w i))-Real.log (D (v i))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, C*(‖w i‖^2+‖v i‖^2) := Finset.sum_le_sum fun i _ ↦ hLog i
      _ ≤ C*(A^2+4*H^2)*∑ i, ‖ξ i‖^2 := by
        rw [← Finset.mul_sum,Finset.sum_add_distrib,mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hC.le
        exact (add_le_add hSumW hSumV).trans_eq (by ring)
      _ ≤ _ := (mul_le_mul_of_nonneg_left hHS (by positivity)).trans_eq (by ring)
  · change (∏ i, D (w i))/(∏ i, D (v i))=Real.exp ε
    dsimp only [ε]
    rw [Real.exp_sum,← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [Real.exp_sub,Real.exp_log (hWpos i),Real.exp_log (hVpos i)]

theorem exists_ginibreCyclicHaarJacobian_formula (hk : 0<k) {qMax : ℝ}
    (hqMax₀ : 0≤qMax) (hqMax₁ : qMax<1) :
    ∃ C δ : ℝ, 0<C ∧ 0<δ ∧ ∀ l : ℕ, ∀ q ∈ Icc (0:ℝ) qMax, ∀ x : Fin (l+1) × I → ℝ,
      (∀ i, ‖ginibreCyclicCoordinateMatrix x i‖≤δ) →
      let ξ := ginibreCyclicCoordinateMatrix x
      let prev := (finRotate (l+1)).symm
      let β₀ := ginibreAngularIncrementWeight q
      let β₁ := 1-β₀
      let y := ginibreCyclicCoordinateTransfer prev β₀ β₁ x
      ∃ ε : ℝ, |ε|≤C*∑ i, ginibreHilbertSchmidtSq (ξ i) ∧
        |(ginibreCyclicCoordinateJacobianMatrix prev β₀ β₁ x).det| *
          (ginibreAngularProductChartDensity y / ginibreAngularProductChartDensity x) =
          (β₁^(l+1)-(-β₀)^(l+1))^(k*k)*Real.exp ε := by
  obtain ⟨A,d,hA,hd,hDet⟩ := exists_ginibreCyclicCoordinateJacobian_formula (k:=k) hk hqMax₀ hqMax₁
  obtain ⟨B,e,hB,he,hRatio⟩ := exists_ginibreCyclicHaarDensityRatio_formula (k:=k) hk hqMax₀ hqMax₁
  refine ⟨A+B,min d e,by positivity,lt_min hd he,fun l q hq x hx ↦ ?_⟩
  obtain ⟨ε,hε,hd'⟩ := hDet l q hq x (fun i ↦ (hx i).trans (min_le_left _ _))
  obtain ⟨ζ,hζ,_,_,he'⟩ := hRatio l q hq x (fun i ↦ (hx i).trans (min_le_right _ _))
  dsimp only at hd' he' ⊢
  refine ⟨ε+ζ,(abs_add_le _ _).trans ((add_le_add hε hζ).trans_eq (by ring)),?_⟩
  rw [hd',he',Real.exp_add,mul_assoc]

end NHBandPoisson
