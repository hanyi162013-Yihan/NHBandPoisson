module

public import NHBandPoisson.CrossoverBorderCircleControl
public import NHBandPoisson.CrossoverBorderedDeterminantGrade

/-! The inverse sums and the normal entry bounds give a factorial
majorant for all source grades of the bordered determinant. -/

@[expose] public noncomputable section

open Matrix Metric
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

set_option maxHeartbeats 1500000 in
theorem norm_coeff_crossoverBorderedSourcePolynomial_le_of_frames {I : Type*}
    [Fintype I] [LinearOrder I] {p r : ℕ} [Nonempty (Fin r)]
    (D B : Matrix I I ℂ) (V : Matrix I (Fin r) ℂ) (J : Matrix (Fin r) I ℂ)
    (hD : IsUnit D.det) {K C u v M : ℝ}
    (hK : 0<K) (hC : 0≤C) (hu : 0≤u) (hv : 0≤v) (hM : 0≤M)
    (hInv : ‖D⁻¹‖≤K) (hV : ‖V‖≤1) (hJ : ‖J‖≤1)
    (hRow : ∀ i, (∑ j,‖D⁻¹ i j‖)≤C) (hCol : ∀ j, (∑ i,‖D⁻¹ i j‖)≤C)
    (hVE : ∀ i j, ‖V i j‖≤u) (hJE : ∀ i j, ‖J i j‖≤v)
    (hB : ∀ a b : Fin p→I, ‖(B.submatrix a b).det‖≤M) :
    let t := (2*K)⁻¹
    let F := 1+2*(r:ℝ)^2*C*(t*u)*v*(Fintype.card I:ℝ)
    ‖(crossoverBorderedSourcePolynomial D B V J).coeff p‖≤
      (((r.factorial:ℝ)*(3/2)^r)*‖D.det‖)*
        ((2*C)^p*F^r*M*((Fintype.card I:ℝ)^p/(p.factorial:ℝ)))/t^r := by
  intro t F
  have ht : 0<t := by unfold t; positivity
  have hF : 1≤F := le_add_of_nonneg_right (by positivity)
  have hCircle := crossover_border_circle_control D V J hD hK hC hu hv hInv hV hJ
    hRow hCol hVE hJE
  refine (norm_coeff_crossoverBorderedSourcePolynomial_le_factorial (p:=p) (r:=r) D B D⁻¹ V J ht hC hF hM
    (A₀:=(r.factorial:ℝ)*(3/2)^r) (by positivity) hRow ?_ ?_).trans_eq ?_
  · intro a b
    exact hB (b.val.orderEmbOfFin b.property) (a.val.orderEmbOfFin a.property)
  · intro z hz
    obtain ⟨hUnit,hScale,L,U,hCorr,hLU⟩ := hCircle z hz
    refine ⟨hUnit,hScale,L,U,hCorr,fun i ↦ ?_⟩
    calc
      _ ≤ ∑ _ : I,2*(r:ℝ)^2*C*C*(t*u)*v := Finset.sum_le_sum (fun j _ ↦ hLU i j)
      _ = C*(F-1) := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,F]; ring
      _ ≤ C*F := mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hC
  · simp only [Fintype.card_fin]

end NHBandPoisson
