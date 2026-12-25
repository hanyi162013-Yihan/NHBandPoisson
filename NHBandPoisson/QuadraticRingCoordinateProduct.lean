module

public import NHBandPoisson.RingCoordinateEnergySplit
public import NHBandPoisson.QuadraticRingIncrementDensity

/-! A scaled Gaussian ring increment and its inverse-Hessian residual are
independent under the quadratic reference law. -/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set
open scoped ENNReal NNReal

namespace NHBandPoisson

theorem exists_map_quadraticRingGaussianIncrementLaw_eq_coordinate_product
    {q δ W : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1-δ)
    (hW : 0 < W) (k : ℕ) (j : Fin (k+1)) (v : RingIncrements (k+1)) (hV : 0 < v.val j)
    (hv : ∀ y : RingIncrements (k+1), (∑ i, v.val i*flatScoreLinear q (k+1) y.val i) = y.val j) :
    let T := ringCoordinateSplit j v hV.ne' (Real.sqrt W) (Real.sqrt_pos.mpr hW).ne'
    let Q := (quadraticRingGaussianIncrementLaw q W k : Measure (RingIncrements (k+1)))
    ∃ P : ProbabilityMeasure (RingCoordinateKernel j),
      Q.map T = (gaussianReal 0 (v.val j).toNNReal).prod (P : Measure (RingCoordinateKernel j)) := by
  intro T Q
  let E := RingCoordinateKernel j
  let α := pinnedIncrementMeasure k
  let ν : Measure E := addHaar
  let γ := gaussianReal 0 (v.val j).toNNReal
  let u := quadraticRingIncrementWeight (ℓ := k+1) q W
  let f (p : ℝ × E) := u (T.symm p)
  let g (x : ℝ) := gaussianPDF 0 (v.val j).toNNReal x
  let w (y : E) := u y.val
  let b := Real.sqrt (2*Real.pi*v.val j)
  have hb : 0 < b := by dsimp [b]; positivity [Real.pi_pos]
  have hT := T.continuous.measurable
  have hu : Measurable u := measurable_quadraticRingIncrementWeight q W (k+1)
  have hf : Measurable f := hu.comp T.symm.continuous.measurable
  have hg : Measurable g := measurable_gaussianPDF _ _
  have hw : Measurable w := hu.comp measurable_subtype_coe
  have hγ : γ = (volume : Measure ℝ).withDensity g :=
    gaussianReal_of_var_ne_zero _ (by simpa only [ne_eq,Real.toNNReal_eq_zero] using not_le.mpr hV)
  obtain ⟨a,ha₀,haTop,hA⟩ := exists_map_ringCoordinateSplit_pinnedIncrementMeasure
    k j v hV.ne' (Real.sqrt W) (Real.sqrt_pos.mpr hW).ne'
  obtain ⟨c,hc₀,hcTop,hC⟩ := exists_quadraticRingGaussianIncrementLaw_eq_density hq hδ hδ' hBulk hW k
  have hα : α.map T = a • ((volume : Measure ℝ).prod ν) := hA
  have hQ : Q = c • α.withDensity u := hC
  have hPres : MeasurePreserving T α (a • ((volume : Measure ℝ).prod ν)) := ⟨hT,hα⟩
  have hF : u = f ∘ T := by
    funext y
    change u y = u (T.symm (T y))
    rw [T.symm_apply_apply]
  have hEq (p : ℝ × E) : f p = ENNReal.ofReal b*(g p.1*w p.2) := by
    unfold f g w u quadraticRingIncrementWeight gaussianPDF gaussianPDFReal
    have hSplit : W*quadraticRingEnergy q (T.symm p).val =
        W*quadraticRingEnergy q p.2.val.val+p.1^2/(2*v.val j) :=
      quadraticRingEnergy_ringCoordinateSplit_symm hW j v hV.ne' hv p
    rw [neg_mul,hSplit,neg_add,Real.exp_add,Real.coe_toNNReal _ hV.le,sub_zero]
    change ENNReal.ofReal (Real.exp (-(W*quadraticRingEnergy q p.2.val.val))*
       Real.exp (-(p.1^2/(2*v.val j)))) =
      ENNReal.ofReal b*(ENNReal.ofReal (b⁻¹*Real.exp (-(p.1^2)/(2*v.val j)))*
        ENNReal.ofReal (Real.exp (-W*quadraticRingEnergy q p.2.val.val)))
    rw [← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hb.le) (Real.exp_nonneg _)),
      ← ENNReal.ofReal_mul hb.le,neg_mul,neg_div]
    congr 1
    let A := Real.exp (-(W*quadraticRingEnergy q p.2.val.val))
    let B := Real.exp (-(p.1^2/(2*v.val j)))
    change A*B = b*(b⁻¹*B*A)
    calc
      _ = (A*B)*(b*b⁻¹) := by rw [mul_inv_cancel₀ hb.ne',mul_one]
      _ = _ := by ring
  let M := ν.withDensity w
  let _ : SigmaFinite M := SigmaFinite.withDensity_of_ne_top' fun _ ↦ ENNReal.ofReal_ne_top
  let d := c*a*ENNReal.ofReal b
  have hProd : Q.map T = d • (γ.prod M) := by
    rw [hQ,Measure.map_smul _ hT.aemeasurable,hF,map_withDensity_comp_of_measurePreserving hPres hf,
      withDensity_smul_measure,smul_smul]
    have h' : f = ENNReal.ofReal b • fun p : ℝ × E ↦ g p.1*w p.2 := funext hEq
    have hFG : Measurable (fun p : ℝ × E ↦ g p.1*w p.2) :=
      (hg.comp measurable_fst).mul (hw.comp measurable_snd)
    rw [h',withDensity_smul _ hFG,← prod_withDensity hg hw,← hγ,smul_smul]
  let P : Measure E := d • M
  have hP : Q.map T = γ.prod P := by rw [hProd,show P = d • M from rfl,Measure.prod_smul_right]
  let _ : IsProbabilityMeasure (Q.map T) := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  have hMass : (γ.prod P) univ = 1 := hP ▸ measure_univ
  rw [← univ_prod_univ,Measure.prod_prod,measure_univ,one_mul] at hMass
  exact ⟨⟨P,⟨hMass⟩⟩,hP⟩

end NHBandPoisson
