module

public import NHBandPoisson.CrossoverCompactHeatQuadraticMoment
public import NHBandPoisson.CrossoverCompactHeatLogStandardLaw
public import NHBandPoisson.GaussianProductSquareSumBound
public import NHBandPoisson.WeightedGaussianSums

/-! The Gaussian value of the quadratic heat correction is the same
Weyl energy coefficient that appears in the time correction. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators NNReal ENNReal Topology Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "V[" k "]" => (Fin k×Fin k→ℝ)
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "G" => ComplexUnitary (Fin k)

def crossoverCompactStandardHeatQuadratic (k : ℕ) (x : Fin k×Fin k→ℝ) : ℝ :=
  ((k:ℝ)*(∑ p,x p^2)-(∑ i : Fin k,x (i,i))^2)/24

theorem continuous_crossoverCompactStandardHeatQuadratic (k : ℕ) :
    Continuous (crossoverCompactStandardHeatQuadratic k) := by
  unfold crossoverCompactStandardHeatQuadratic
  fun_prop

theorem crossoverCompactStandardHeatQuadratic_nonneg (k : ℕ) (x : V[k]) :
    0≤crossoverCompactStandardHeatQuadratic k x := by
  have hDiag : (∑ i : Fin k,(x (i,i))^2)≤∑ p,x p^2 := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_le_sum fun i _ ↦ Finset.single_le_sum
      (fun j _ ↦ sq_nonneg (x (i,j))) (Finset.mem_univ i)
  have h := sq_sum_le_card_mul_sum_sq (s:=(Finset.univ : Finset (Fin k))) (f:=fun i ↦ x (i,i))
  simp only [Finset.card_univ,Fintype.card_fin] at h
  apply div_nonneg _ (by norm_num)
  exact sub_nonneg.mpr (h.trans (mul_le_mul_of_nonneg_left hDiag (Nat.cast_nonneg _)))

theorem crossoverCompactHeatQuadratic_standardized (ζ : G→M) (t : ℝ) (ht : 0<t)
    (u : G) (hX : (ζ u).IsHermitian) :
    crossoverCompactHeatQuadratic (ζ u) =
      t*crossoverCompactStandardHeatQuadratic k (crossoverCompactStandardizedLog ζ t u) := by
  let x := crossoverCompactStandardizedLog ζ t u
  have hC : crossoverCompactHeatCoordinates t x=ginibreHermitianCoordinateReadout k (ζ u) := by
    funext p
    have hW : crossoverCompactFrobeniusWeight p≠0 := by
      unfold crossoverCompactFrobeniusWeight
      split_ifs
      · norm_num
      · exact inv_ne_zero (Real.sqrt_pos.2 (by norm_num)).ne'
    have hT := (Real.sqrt_pos.2 ht).ne'
    dsimp only [x,crossoverCompactHeatCoordinates,crossoverCompactStandardizedLog]
    field_simp
  have hR : ginibreHermitianCoordinateMap k (crossoverCompactHeatCoordinates t x)=ζ u := by
    rw [hC,ginibreHermitianCoordinateMap_readout_of_isHermitian _ hX]
  have hHS : ginibreHilbertSchmidtSq (ζ u)=t*(∑ p,x p^2) := by
    rw [← hR,ginibreHilbertSchmidtSq_crossoverCompactHeatCoordinates ht]
  have hTrace : (ζ u).trace.re=Real.sqrt t*(∑ i : Fin k,x (i,i)) := by
    rw [← hR,ginibreHermitianCoordinateMap_apply,Matrix.trace,Complex.re_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.diag_apply,ginibreHermitianRealCoordinates,hermitianMatrixOfCoordinates_diag,Complex.ofReal_re]
    simp [crossoverCompactHeatCoordinates,crossoverCompactFrobeniusWeight]
  rw [crossoverCompactHeatQuadratic,hHS,hTrace,mul_pow,Real.sq_sqrt ht.le]
  unfold crossoverCompactStandardHeatQuadratic
  change _=t*(((k:ℝ)*(∑ p,x p^2)-(∑ i : Fin k,x (i,i))^2)/24)
  ring

theorem memLp_and_integral_crossoverCompactStandardHeatQuadratic_gaussian (k : ℕ) :
    let γ := Measure.pi (fun _ : Fin k×Fin k ↦ gaussianReal 0 1)
    MemLp (crossoverCompactStandardHeatQuadratic k) 2 γ ∧
      (∫ x,crossoverCompactStandardHeatQuadratic k x ∂γ)=crossoverCompactHeatTimeCoefficient k := by
  intro γ
  let η := gaussianReal 0 1
  let w (p : Fin k×Fin k) : ℝ := if p.1=p.2 then 1 else 0
  let S (x : V[k]) := ∑ p,x p^2
  let Z (x : V[k]) := ∑ i : Fin k,x (i,i)
  have hW (x : V[k]) : weightedProductSum w (id : ℝ→ℝ) x=Z x := by
    unfold weightedProductSum Z
    rw [Fintype.sum_prod_type]
    simp [w]
  have hL (p : Fin k×Fin k) : MemLp (fun x : V[k] ↦ (x p)^2) 2 γ :=
    (memLp_sq_gaussianReal_zero 1).comp_measurePreserving (measurePreserving_eval (fun _ : Fin k×Fin k ↦ η) p)
  have hS : MemLp S 2 γ := by
    simpa only [S,Finset.sum_apply] using memLp_finsetSum (s:=Finset.univ) (fun p _ ↦ hL p)
  have hSint : (∫ x,S x ∂γ)=(k:ℝ)^2 := by
    have hOne (p : Fin k×Fin k) : (∫ x : V[k],(x p)^2 ∂γ)=1 := by
      have hp : MeasurePreserving (Function.eval p) γ η := measurePreserving_eval (fun _ : Fin k×Fin k ↦ η) p
      have hM : Measurable (fun z : ℝ ↦ z^2) := measurable_id.pow_const _
      have hh := integral_map hp.aemeasurable (hM.aestronglyMeasurable
        (μ:=γ.map (Function.eval p)))
      rw [hp.map_eq] at hh
      exact hh.symm.trans (by simpa [η] using integral_sq_gaussianReal_zero 1)
    unfold S
    rw [integral_finsetSum _ (fun p _ ↦ (hL p).integrable (by norm_num : (1:ℝ≥0∞)≤2))]
    simp_rw [hOne]
    simp [Fintype.card_prod,nsmul_eq_mul,pow_two]
  have hN (i : Fin k) : MemLp (fun x : V[k] ↦ x (i,i)) 4 γ :=
    (memLp_id_gaussianReal 4 : MemLp (id : ℝ→ℝ) 4 η).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin k×Fin k ↦ η) (i,i))
  have hZ : MemLp Z 4 γ := by
    simpa only [Z,Finset.sum_apply] using memLp_finsetSum (s:=Finset.univ) (fun i _ ↦ hN i)
  have hZ₂ : MemLp Z 2 γ := hZ.mono_exponent (by norm_num)
  have hZSq : MemLp (fun x ↦ (Z x)^2) 2 γ := by
    have h := hZ.norm_rpow_div (2:ℝ≥0∞)
    have hE : (4:ℝ≥0∞)/2=2 := by
      rw [show (4:ℝ≥0∞)=2*2 by norm_num,ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]
    rw [hE] at h
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs] using h
  have hZMean : (∫ x,Z x ∂γ)=0 := by
    have hh := integral_weightedProductSum η w (memLp_id_gaussianReal 2 : MemLp (id : ℝ→ℝ) 2 η)
    have hZero : (∫ y : ℝ,y ∂η)=0 := integral_id_gaussianReal
    change (∫ x,weightedProductSum w (id : ℝ→ℝ) x ∂γ)=(∑ i,w i)*(∫ y,y ∂η) at hh
    simpa only [hW,hZero,mul_zero] using hh
  have hZvar : variance Z γ=k := by
    have hh := variance_weightedProductSum η w (memLp_id_gaussianReal 2 : MemLp (id : ℝ→ℝ) 2 η)
    have hSum : (∑ p,(w p)^2)=(k:ℝ) := by
      rw [Fintype.sum_prod_type]
      simp [w]
    have hw : weightedProductSum w (id : ℝ→ℝ)=Z := funext hW
    rw [hw,hSum,variance_id_gaussianReal,NNReal.coe_one,mul_one] at hh
    exact hh
  have hZint : (∫ x,(Z x)^2 ∂γ)=k := by
    rw [variance_eq_sub hZ₂,hZMean,zero_pow (by decide : (2:ℕ)≠0),sub_zero] at hZvar
    exact hZvar
  have hS₂ := (hS.const_mul (k:ℝ)).sub hZSq
  refine ⟨?_,?_⟩
  · have he : crossoverCompactStandardHeatQuadratic k = fun x ↦ (24:ℝ)⁻¹*((k:ℝ)*S x-(Z x)^2) := by
      funext x
      unfold crossoverCompactStandardHeatQuadratic S Z
      ring
    rw [he]
    simpa only [Pi.sub_apply] using hS₂.const_mul (24:ℝ)⁻¹
  · change (∫ x,((k:ℝ)*S x-(Z x)^2)/24 ∂γ)=_
    rw [integral_div,integral_sub ((hS.const_mul _).integrable (by norm_num)) (hZSq.integrable (by norm_num)),
      integral_const_mul,hSint,hZint,crossoverCompactHeatTimeCoefficient]
    ring

end NHBandPoisson
