module

public import NHBandPoisson.CrossoverCenterPositiveLagCentering
public import NHBandPoisson.CrossoverCenterPositiveLagSummability
public import NHBandPoisson.CrossoverGaussianWeightedRows

/-! The Gaussian constant mode removed by centering has a bounded
contribution before dividing the Hessian by the width. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Matrix

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "P[" k "]" => (Fin (k+1)×Fin (k+1))
local notation "μ[" l "," k "]" => Measure.pi (fun _ : J[l]×P[k] ↦ gaussianReal 0 1)

private theorem integrable_and_integral_sq_centerGaussianCoordinateSum {k l : ℕ} (p : P[k]) :
    Integrable (fun x : J[l]×P[k]→ℝ ↦ (∑ i : J[l],x (i,p))^2) μ[l,k] ∧
      (∫ x : J[l]×P[k]→ℝ,(∑ i : J[l],x (i,p))^2 ∂μ[l,k])=((l+1:ℕ):ℝ) := by
  classical
  let a (q : J[l]×P[k]) : ℝ := if q.2=p then 1 else 0
  have h (x : J[l]×P[k]→ℝ) : (∑ q,a q*x q)=∑ i : J[l],x (i,p) := by
    simp only [Fintype.sum_prod_type,a,ite_mul,zero_mul,one_mul,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have ha : (∑ q,a q^2)=((l+1:ℕ):ℝ) := by
    simp only [Fintype.sum_prod_type,a,ite_pow,one_pow,zero_pow (by decide : (2:ℕ)≠0),
      Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_one]
  simpa only [h,ha] using integrable_and_integral_sq_gaussianProduct_weighted_sum a

theorem integrable_and_integral_crossoverCenterPositiveGaussianMean (k l : ℕ) (w : ℕ→ℝ) :
    let A := crossoverSourceFilteredHermitian (k:=k+1) (L:=l+1) (Finset.range (l+1)) w
    let E (x : J[l]×P[k]→ℝ) := ((l+1:ℕ):ℝ)*ginibreHilbertSchmidtSq (crossoverCenterPositiveMassMean (A x))
    Integrable E μ[l,k] ∧ (∫ x,E x ∂μ[l,k])=
      ((k+1:ℕ):ℝ)^2*(∑ j ∈ Finset.range (l+1),w j)^2 := by
  intro A E
  let L : ℝ := ((l+1:ℕ):ℝ)
  let s := ∑ j ∈ Finset.range (l+1),w j
  let f (p : P[k]) (x : J[l]×P[k]→ℝ) := (∑ i : J[l],x (i,p))^2
  have hI (p : P[k]) : Integrable (f p) μ[l,k] :=
    (integrable_and_integral_sq_centerGaussianCoordinateSum p).1
  have hE (p : P[k]) : (∫ x,f p x ∂μ[l,k])=L :=
    (integrable_and_integral_sq_centerGaussianCoordinateSum p).2
  have h (x : J[l]×P[k]→ℝ) : E x=(L*(s/L)^2)*∑ p,f p x := by
    change L*ginibreHilbertSchmidtSq (crossoverCenterPositiveMassMean
      (crossoverSourceFilteredHermitian (Finset.range (l+1)) w x))=_
    rw [crossoverCenterPositiveMassMean_sourceFiltered,ginibreHilbertSchmidtSq_crossoverCompactFrobeniusCoordinates]
    simp only [f,L,s,mul_pow,← Finset.mul_sum,mul_assoc]
  rw [show E=_ from funext h]
  refine ⟨(integrable_finsetSum _ fun p _ ↦ hI p).const_mul _,?_⟩
  rw [integral_const_mul,integral_finsetSum _ (fun p _ ↦ hI p)]
  simp only [hE,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
  have hL : 0<L := by unfold L; positivity
  change L*(s/L)^2*(((k+1:ℕ):ℝ)*((k+1:ℕ):ℝ)*L)=_
  field_simp
  ring

set_option maxHeartbeats 11500000 in
theorem exists_integral_norm_crossoverCenterPositiveGaussianCentering_le (k : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ l : ℕ, 3≤l+1 → ∀ w : ℕ→ℝ,
      let A := crossoverSourceFilteredHermitian (k:=k+1) (Finset.range (l+1)) w
      let B := crossoverSourceFilteredHermitian (k:=k+1) (Finset.range (l+1)) (crossoverPinnedScalarFilter (l+1) w)
      let D (x : J[l]×P[k]→ℝ) := ‖crossoverCenterHermitianPositiveLagCoefficient (A x)-
        crossoverCenterHermitianPositiveLagCoefficient (B x)‖
      Integrable D μ[l,k] ∧ (∫ x, D x ∂μ[l,k])≤C*(∑ j ∈ Finset.range (l+1),|w j|)^2 := by
  obtain ⟨C,hC,H⟩ := exists_sum_norm_crossoverCenterPositiveTraceLogLag_le
  let d : ℝ := ((k+1:ℕ):ℝ)
  refine ⟨d^3*C,by positivity,?_⟩
  intro l hl w A B D
  let L : ℝ := ((l+1:ℕ):ℝ)
  let s : ℝ := ∑ j ∈ Finset.range (l+1),w j
  let u : ℂ := ((k+1:ℕ):ℂ)*((l+1:ℕ):ℂ)*(∑ h : J[l],crossoverCenterPositiveTraceLogLag h)
  let f (p : P[k]) (x : J[l]×P[k]→ℝ) := (∑ i : J[l],x (i,p))^2
  have hI (p : P[k]) : Integrable (f p) μ[l,k] :=
    (integrable_and_integral_sq_centerGaussianCoordinateSum p).1
  have hE (p : P[k]) : (∫ x,f p x ∂μ[l,k])=L :=
    (integrable_and_integral_sq_centerGaussianCoordinateSum p).2
  have hD (x : J[l]×P[k]→ℝ) : D x=(‖u‖*(s/L)^2)*∑ p,f p x := by
    have hB : B x=(fun i ↦ A x i-crossoverCenterPositiveMassMean (A x)) := by
      funext i
      exact crossoverSourceFilteredHermitian_pinned_eq_centered w x i
    change ‖crossoverCenterHermitianPositiveLagCoefficient (A x)-
      crossoverCenterHermitianPositiveLagCoefficient (B x)‖=_
    rw [hB,crossoverCenterHermitianPositiveLagCoefficient_sub_centered]
    change ‖u*(crossoverCenterPositiveMassMean (A x)^2).trace‖=_
    rw [show (A x)=crossoverSourceFilteredHermitian (Finset.range (l+1)) w x from rfl,
      crossoverCenterPositiveMassMean_sourceFiltered,pow_two,trace_crossoverCompactFrobeniusCoordinates_mul]
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)]
    simp only [s,L,f,← pow_two,mul_pow,← Finset.mul_sum]
    ring
  rw [show D=(fun x ↦ (‖u‖*(s/L)^2)*∑ p,f p x) from funext hD]
  refine ⟨(integrable_finsetSum _ fun p _ ↦ hI p).const_mul _,?_⟩
  rw [integral_const_mul,integral_finsetSum _ (fun p _ ↦ hI p)]
  simp only [hE,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
  have hu : ‖u‖≤d*L*C := by
    simp only [u,norm_mul,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (H l hl)) (by positivity)
  have hL : 0<L := by unfold L; positivity
  have hAbs : |s|≤∑ j ∈ Finset.range (l+1),|w j| := Finset.abs_sum_le_sum_abs _ _
  calc
    _ ≤ d*L*C*(s/L)^2*(d*d*L) := by gcongr
    _ = d^3*C*|s|^2 := by rw [sq_abs]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) hAbs 2) (by positivity)

end NHBandPoisson
