module

public import NHBandPoisson.CrossoverCompactDetQuadraticScore
public import NHBandPoisson.GaussianProductSquareSumBound
public import Mathlib.MeasureTheory.Integral.Prod

/-! The stationary determinant quadratic is the coordinate variance
of the filtered Gaussian pair multiplied by the tangent dimension. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Matrix.Norms.Operator

namespace NHBandPoisson

local notation "J[" k "]" => Fin k×Fin k
local notation "V[" k "]" => J[k]→ℝ

set_option maxHeartbeats 7200000 in
theorem integrable_and_integral_crossoverGaussianPair_coordinate_sq (k : ℕ) (A B : ℝ) (i : J[k]) :
    let γ := Measure.pi (fun _ : J[k] ↦ gaussianReal 0 1)
    Integrable (fun x : V[k]×V[k] ↦ (A*x.1 i+B*x.2 i)^2) (γ.prod γ) ∧
      (∫ x : V[k]×V[k],(A*x.1 i+B*x.2 i)^2 ∂γ.prod γ)=A^2+B^2 := by
  intro γ
  let X (x : V[k]×V[k]) := x.1 i
  let Y (x : V[k]×V[k]) := x.2 i
  let η := gaussianReal 0 1
  let e (x : V[k]) := x i
  have he : MeasurePreserving e γ η := measurePreserving_eval (fun _ : J[k] ↦ η) i
  have he₀ : (∫ x,e x ∂γ)=0 := by
    have h := integral_map (μ:=γ) he.aemeasurable
      ((continuous_id : Continuous (id:ℝ→ℝ)).aestronglyMeasurable)
    rw [he.map_eq] at h
    exact h.symm.trans integral_id_gaussianReal
  have he₂ : (∫ x,(e x)^2 ∂γ)=1 := by
    have hC : Continuous (fun x : ℝ ↦ x^2) := continuous_id.pow 2
    have h := integral_map (μ:=γ) he.aemeasurable hC.aestronglyMeasurable
    rw [he.map_eq] at h
    simpa only [NNReal.coe_one] using h.symm.trans (integral_sq_gaussianReal_zero 1)
  have hLp : MemLp e 2 γ := (memLp_id_gaussianReal 2).comp_measurePreserving he
  have hX : MemLp X 2 (γ.prod γ) := hLp.comp_fst γ
  have hY : MemLp Y 2 (γ.prod γ) := hLp.comp_snd γ
  have hL : Integrable (fun x : V[k]×V[k] ↦ (A*X x+B*Y x)^2) (γ.prod γ) := by
    let Z (x : V[k]×V[k]) := A*X x+B*Y x
    have hZ : MemLp Z 2 (γ.prod γ) := (hX.const_mul A).add (hY.const_mul B)
    exact (hZ.integrable_mul hZ).congr (ae_of_all _ fun x ↦ by
      change Z x*Z x=Z x^2
      rw [pow_two])
  have hXi : Integrable (fun x : V[k]×V[k] ↦ X x^2) (γ.prod γ) := by
    exact (hX.integrable_mul hX).congr (ae_of_all _ fun x ↦ by
      change X x*X x=X x^2
      rw [pow_two])
  have hYi : Integrable (fun x : V[k]×V[k] ↦ Y x^2) (γ.prod γ) := by
    exact (hY.integrable_mul hY).congr (ae_of_all _ fun x ↦ by
      change Y x*Y x=Y x^2
      rw [pow_two])
  have hXX : (∫ x : V[k]×V[k],X x^2 ∂γ.prod γ)=1 := by
    change (∫ x : V[k]×V[k],(fun a : V[k] ↦ (e a)^2) x.1 ∂γ.prod γ)=1
    erw [integral_fun_fst (fun a : V[k] ↦ (e a)^2),probReal_univ,one_smul,he₂]
  have hYY : (∫ x : V[k]×V[k],Y x^2 ∂γ.prod γ)=1 := by
    change (∫ x : V[k]×V[k],(fun a : V[k] ↦ (e a)^2) x.2 ∂γ.prod γ)=1
    erw [integral_fun_snd (fun a : V[k] ↦ (e a)^2),probReal_univ,one_smul,he₂]
  have hXY : (∫ x : V[k]×V[k],X x*Y x ∂γ.prod γ)=0 := by
    change (∫ x : V[k]×V[k],e x.1*e x.2 ∂γ.prod γ)=0
    rw [integral_prod_mul,he₀,zero_mul]
  refine ⟨hL,?_⟩
  change (∫ x : V[k]×V[k],(A*X x+B*Y x)^2 ∂γ.prod γ)=_
  have h (x : V[k]×V[k]) : (A*X x+B*Y x)^2=(A^2*X x^2+(2*A*B)*(X x*Y x))+B^2*Y x^2 := by ring
  simp_rw [h]
  have hXYi : Integrable (fun x ↦ X x*Y x) (γ.prod γ) := hX.integrable_mul hY
  erw [integral_add ((hXi.const_mul (A^2)).add (hXYi.const_mul (2*A*B))) (hYi.const_mul (B^2)),
    integral_add (hXi.const_mul (A^2)) (hXYi.const_mul (2*A*B))]
  simp only [integral_const_mul,hXX,hYY,hXY,mul_one,mul_zero,add_zero]

set_option maxHeartbeats 6500000 in
theorem integral_crossoverCompactStandardizedDetQuadratic_adjacent (k : ℕ) (r A d : ℝ) :
    let γ := Measure.pi (fun _ : J[k] ↦ gaussianReal 0 1)
    let a := ginibreAngularIncrementWeight 0
    let b := 1-a
    (∫ x : V[k]×V[k],crossoverCompactStandardizedDetQuadratic (r • x.2,A • x.1+d • x.2) ∂γ.prod γ)=
      (-(1/3:ℝ))*(k:ℝ)^2*((b*A)^2+(a*r+b*d)^2) := by
  intro γ a b
  let C (i : J[k]) (x : V[k]×V[k]) := ((b*A)*x.1 i+(a*r+b*d)*x.2 i)^2
  have hEq (x : V[k]×V[k]) :
      crossoverCompactStandardizedDetQuadratic (r • x.2,A • x.1+d • x.2) =
        (-(1/3:ℝ))*∑ i,C i x := by
    change (-(1/3:ℝ))*(∑ i,(a*(r*x.2 i)+b*(A*x.1 i+d*x.2 i))^2)=_
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    unfold C
    ring
  have hC (i : J[k]) := integrable_and_integral_crossoverGaussianPair_coordinate_sq k (b*A) (a*r+b*d) i
  simp_rw [hEq]
  rw [integral_const_mul,integral_finsetSum _ (fun i _ ↦ (hC i).1)]
  simp only [(hC _).2,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
  ring

end NHBandPoisson
