module

public import NHBandPoisson.CrossoverCholeskyShearVolume
public import NHBandPoisson.CrossoverConeCongruenceMetric
public import NHBandPoisson.CrossoverConeEndpointChart

/-! In sequential Cholesky coordinates the shear in each row has
the expected volume multiplier. The product of these multipliers
is the diagonal part of the left Haar density. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "E[" k "]" => EuclideanSpace ℝ (Fin k×Fin 2)
local notation "Y[" k "]" => crossoverCholeskyEndpointSpace k

theorem det_crossoverCholeskyStateFromEndpoints (k : ℕ) (p : Y[k]) :
    let x := crossoverCholeskyStateFromEndpoints k p
    x.2.det=(Real.exp (∑ i,x.1 i):ℂ) := by
  intro x
  obtain ⟨hL,hD⟩ := crossoverCholeskyStateFromEndpoints_lower_and_diag k p
  rw [Matrix.det_of_isLowerTriangular _ hL]
  simp only [x,hD,← Complex.ofReal_prod,← Real.exp_sum]

theorem map_crossoverCholeskySequentialLeftShear_volume (k : ℕ) (p : Y[k]) (b : ℝ) (z : E[k+1]) :
    let x := crossoverCholeskyStateFromEndpoints k p
    let C := (Real.exp b:ℂ) • (x.2)⁻¹
    (volume:Measure E[k+1]).map
      (fun h ↦ z+gaussianMatrixReadout (gaussianComplexMatrixRealification Cᴴ) h)=
        ENNReal.ofReal (Real.exp (2*((∑ i,x.1 i)-(k+1:ℕ)*b))) • volume := by
  intro x C
  let D (h : E[k+1]) := gaussianMatrixReadout (gaussianComplexMatrixRealification Cᴴ) h
  let F (h : E[k+1]) := z+h
  have hx : x.2.det=(Real.exp (∑ i,x.1 i):ℂ) := det_crossoverCholeskyStateFromEndpoints k p
  have hDet : C.det=(Real.exp (((k+1:ℕ):ℝ)*b-(∑ i,x.1 i)):ℂ) := by
    unfold C
    rw [Matrix.det_smul,Matrix.det_nonsing_inv,Ring.inverse_eq_inv,hx,Fintype.card_fin,
      ← Complex.ofReal_inv,← Real.exp_neg,← Complex.ofReal_pow,← Real.exp_nat_mul,
      ← Complex.ofReal_mul,← Real.exp_add,sub_eq_add_neg]
  have hPos : Cᴴ.det≠0 := by
    rw [Matrix.det_conjTranspose,hDet]
    exact star_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))
  have hD : Measurable D := (continuous_gaussianMatrixReadout_joint.comp
    (continuous_const.prodMk continuous_id : Continuous (fun h : E[k+1] ↦ (gaussianComplexMatrixRealification Cᴴ,h)))).measurable
  have hF : Measurable F := measurable_const.add measurable_id
  have hNorm : Complex.normSq Cᴴ.det=Real.exp (2*(((k+1:ℕ):ℝ)*b-(∑ i,x.1 i))) := by
    rw [Matrix.det_conjTranspose,Complex.star_def,Complex.normSq_conj,hDet,Complex.normSq_ofReal,
      ← Real.exp_add]
    congr 1
    ring
  change (volume:Measure E[k+1]).map (F ∘ D)=_
  rw [← Measure.map_map hF hD,map_gaussianMatrixReadout_realification_volume _ hPos,Measure.map_smul _ hF.aemeasurable]
  have hTrans : (volume:Measure E[k+1]).map F=volume := map_add_left_eq_self volume z
  rw [hTrans,hNorm,← Real.exp_neg]
  congr 3
  ring

theorem crossoverCholeskySequentialVolumeDensity_snoc {k : ℕ} (x : Fin k→ℝ) (b : ℝ) :
    crossoverCholeskySequentialVolumeDensity (Fin.snoc (α:=fun _ ↦ ℝ) x b)=
      (2:ℝ)^(k+1)*crossoverCholeskySequentialVolumeDensity x*Real.exp (2*((∑ i,x i)-(k:ℝ)*b)) := by
  simp only [crossoverCholeskySequentialVolumeDensity_eq]
  have hDim : k+1+ginibreTriangularDimension (k+1)=k+1+(k+ginibreTriangularDimension k) := by
    simp only [ginibreTriangularDimension,Fin.sum_univ_castSucc,Fin.val_castSucc,Fin.val_last]
    omega
  have hExp : (∑ i : Fin (k+1),2*((k+1:ℕ)-1-2*(i.val:ℝ))*Fin.snoc (α:=fun _ ↦ ℝ) x b i)=
      (∑ i : Fin k,2*((k:ℝ)-1-2*i.val)*x i)+2*((∑ i,x i)-(k:ℝ)*b) := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc,Fin.snoc_last,Fin.val_castSucc,Fin.val_last]
    push_cast
    have hSum : (∑ i : Fin k,2*((k:ℝ)+1-1-2*i.val)*x i)=
        (∑ i : Fin k,2*((k:ℝ)-1-2*i.val)*x i)+2*(∑ i : Fin k,x i) := by
      rw [Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hSum]
    ring
  rw [hDim,pow_add,hExp,Real.exp_add]
  ring

end NHBandPoisson
