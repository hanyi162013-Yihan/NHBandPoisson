module

public import NHBandPoisson.ComplexWishartDensityCoordinates
public import NHBandPoisson.ComplexTupleVolume

/-! The square complex Wishart density in real-diagonal, complex-upper coordinates. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory MeasureTheory.Measure ProbabilityTheory Set
open scoped ENNReal NNReal ComplexOrder BigOperators

namespace NHBandPoisson

def complexWishartSquareDensityConstant : ℕ → ℝ≥0∞
  | 0 => 1
  | k+1 => ((k.factorial : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((Real.pi⁻¹)^k)) *
      complexWishartSquareDensityConstant k

theorem complexWishartSquareDensityConstant_ne_top (k : ℕ) :
    complexWishartSquareDensityConstant k ≠ ⊤ := by
  induction k with
  | zero => exact ENNReal.one_ne_top
  | succ k ih =>
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.inv_ne_top.mpr (by exact_mod_cast Nat.factorial_ne_zero k)) ENNReal.ofReal_ne_top) ih

def complexWishartSquareWeight {k : ℕ} (x : HermitianMatrixCoordinates k) : ℝ≥0∞ := by
  classical
  let A := hermitianMatrixOfCoordinates x
  exact if A.PosDef then ENNReal.ofReal (Real.exp (-A.trace.re)) else 0

theorem measurable_complexWishartSquareWeight (k : ℕ) :
    Measurable (complexWishartSquareWeight (k := k)) := by
  classical
  unfold complexWishartSquareWeight
  apply Measurable.ite (measurableSet_hermitianMatrixOfCoordinates_posDef k) _ measurable_const
  exact (Real.continuous_exp.comp ((Complex.continuous_re.comp continuous_id.matrix_trace).comp
    (continuous_hermitianMatrixOfCoordinates k)).neg).measurable.ennreal_ofReal

private theorem complexWishartSquareWeight_split {k : ℕ} {r : ℝ} (hr : 0 < r)
    (z : Fin k → ℂ) (x : HermitianMatrixCoordinates k) :
    let t := Real.sqrt r
    let C := hermitianMatrixReadout (complexWishartSchurRankOne z)
    let y := (hermitianMatrixCoordinateSplitEquiv k).symm (r,(t • z,x+C))
    hermitianMatrixOfCoordinates y = complexWishartSchurExtension r z (hermitianMatrixOfCoordinates x) ∧
    complexWishartSquareWeight y = ENNReal.ofReal (Real.exp (-r)) *
      (ENNReal.ofReal (Real.exp (-directionLengthSq z)) * complexWishartSquareWeight x) := by
  intro t C y
  have ht : t ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  have hA : hermitianMatrixOfCoordinates y =
      complexWishartSchurExtension r z (hermitianMatrixOfCoordinates x) := by
    change hermitianMatrixOfCoordinates ((hermitianMatrixCoordinateSplitEquiv k).symm (r,(t • z,x+C))) = _
    rw [hermitianMatrixOfCoordinates_splitSchur hr]
    change complexWishartSchurExtension r (t⁻¹ • (t • z))
      (hermitianMatrixOfCoordinates (x+C-hermitianMatrixReadout
        (complexWishartSchurRankOne (t⁻¹ • (t • z))))) = _
    rw [smul_smul,inv_mul_cancel₀ ht,one_smul]
    change complexWishartSchurExtension r z (hermitianMatrixOfCoordinates (x+C-C)) = _
    rw [add_sub_cancel_right]
  refine ⟨hA,?_⟩
  unfold complexWishartSquareWeight
  dsimp only
  rw [hA, posDef_complexWishartSchurExtension r hr,trace_re_complexWishartSchurExtension]
  split_ifs with h
  · rw [show -(r + directionLengthSq z + (hermitianMatrixOfCoordinates x).trace.re) =
        -r + (-directionLengthSq z + -(hermitianMatrixOfCoordinates x).trace.re) by ring,
      Real.exp_add,Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _),ENNReal.ofReal_mul (Real.exp_nonneg _)]
  · rw [mul_zero,mul_zero]

private theorem complexWishartSquareWeight_split_eq_zero {k : ℕ} {r : ℝ} (hr : r ≤ 0)
    (w : Fin k → ℂ) (x : HermitianMatrixCoordinates k) :
    complexWishartSquareWeight ((hermitianMatrixCoordinateSplitEquiv k).symm (r,(w,x))) = 0 := by
  let y := (hermitianMatrixCoordinateSplitEquiv k).symm (r,(w,x))
  have h := congrArg Prod.fst ((hermitianMatrixCoordinateSplitEquiv k).apply_symm_apply (r,(w,x)))
  rw [hermitianMatrixCoordinateSplitEquiv_apply] at h
  have hy : y.1 0 = r := h
  unfold complexWishartSquareWeight
  apply ite_eq_right
  intro hPD
  have hPos := (Complex.pos_iff.mp (hPD.diag_pos (i := 0))).1
  rw [hermitianMatrixOfCoordinates_diag,Complex.ofReal_re,hy] at hPos
  exact (not_lt_of_ge hr) hPos

private theorem lintegral_complexWishartSquareWeight_split {k : ℕ}
    {f : Matrix (Fin (k+1)) (Fin (k+1)) ℂ → ℝ≥0∞} (hf : Measurable f)
    {r : ℝ} (hr : 0 < r) :
    let e := hermitianMatrixCoordinateSplitEquiv k
    let G (y : HermitianMatrixCoordinates (k+1)) :=
      complexWishartSquareWeight y * f (hermitianMatrixOfCoordinates y)
    (∫⁻ w : Fin k → ℂ, ∫⁻ x : HermitianMatrixCoordinates k, G (e.symm (r,(w,x)))) =
      ENNReal.ofReal (r^k * Real.exp (-r)) *
        ∫⁻ z : Fin k → ℂ, ENNReal.ofReal (Real.exp (-directionLengthSq z)) *
          ∫⁻ x : HermitianMatrixCoordinates k, complexWishartSquareWeight x *
            f (complexWishartSchurExtension r z (hermitianMatrixOfCoordinates x)) := by
  intro e G
  let t := Real.sqrt r
  have ht : 0 < t := Real.sqrt_pos.mpr hr
  have hG : Measurable G := (measurable_complexWishartSquareWeight _).mul
    (hf.comp (continuous_hermitianMatrixOfCoordinates _).measurable)
  let F (p : (Fin k → ℂ) × HermitianMatrixCoordinates k) := G (e.symm (r,p))
  have hF : Measurable F := (hG.comp e.symm.measurable).comp (measurable_const.prodMk measurable_id)
  let H (w : Fin k → ℂ) := ∫⁻ x, F (w,x)
  have hH : Measurable H := hF.lintegral_prod_right'
  have hChange : (∫⁻ w, H w) = ENNReal.ofReal (r^k) * ∫⁻ z, H (t • z) := by
    have hJ : Measurable (fun z ↦ H (t • z)) := hH.comp (measurable_const_smul t)
    have hScale (w : Fin k → ℂ) : t • (t⁻¹ • w) = w := by
      rw [smul_smul,mul_inv_cancel₀ ht.ne',one_smul]
    simpa only [hScale,inv_pow,inv_inv,pow_mul,show t^2 = r from Real.sq_sqrt hr.le] using
      lintegral_complexTuple_smul k (inv_pos.mpr ht) hJ
  change (∫⁻ w, H w) = _
  rw [hChange]
  have hLocal (z : Fin k → ℂ) :
      H (t • z) = ENNReal.ofReal (Real.exp (-r)) *
        (ENNReal.ofReal (Real.exp (-directionLengthSq z)) *
          ∫⁻ x : HermitianMatrixCoordinates k, complexWishartSquareWeight x *
            f (complexWishartSchurExtension r z (hermitianMatrixOfCoordinates x))) := by
    let C := hermitianMatrixReadout (complexWishartSchurRankOne z)
    let J (x : HermitianMatrixCoordinates k) := F (t • z,x)
    have hJ : Measurable J := hF.comp (measurable_const.prodMk measurable_id)
    have hShift : (∫⁻ x, J (x+C)) = ∫⁻ x, J x := by
      have hMap : (volume : Measure (HermitianMatrixCoordinates k)).map (· + C) = volume := by
        change ((volume : Measure (Fin k → ℝ)).prod (volume : Measure (FlagLowerEntry k → ℂ))).map
          (· + C) = _
        exact map_add_right_eq_self _ C
      rw [← lintegral_map hJ (measurable_add_const C),hMap]
    change (∫⁻ x, J x) = _
    rw [← hShift,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro x
    obtain ⟨hA,hW⟩ := complexWishartSquareWeight_split hr z x
    unfold J F G
    rw [hA,hW, mul_assoc,mul_assoc]
  simp_rw [hLocal]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← mul_assoc,← ENNReal.ofReal_mul (pow_nonneg hr.le _)]

set_option maxHeartbeats 2400000 in
theorem lintegral_complexWishartLaw_square_eq_density (k : ℕ)
    {f : Matrix (Fin k) (Fin k) ℂ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ A, f A ∂complexWishartLaw k k) =
      complexWishartSquareDensityConstant k *
        ∫⁻ x, complexWishartSquareWeight x * f (hermitianMatrixOfCoordinates x) := by
  induction k with
  | zero =>
    have hF (A : Matrix (Fin 0) (Fin 0) ℂ) : f A = f 0 := congrArg f (Subsingleton.elim A 0)
    have hW (x : HermitianMatrixCoordinates 0) : complexWishartSquareWeight x = 1 := by
      have h : hermitianMatrixOfCoordinates x = (1 : Matrix (Fin 0) (Fin 0) ℂ) := Subsingleton.elim _ _
      unfold complexWishartSquareWeight
      rw [h,ite_eq_left (Matrix.PosDef.one (n := Fin 0) (R := ℂ))]
      simp
    have hvol : (volume : Measure (HermitianMatrixCoordinates 0)) univ = 1 := by
      change ((volume : Measure (Fin 0 → ℝ)).prod (volume : Measure (FlagLowerEntry 0 → ℂ))) univ = 1
      rw [← Set.univ_prod_univ,Measure.prod_prod,volume_pi_eq_dirac,volume_pi_eq_dirac]
      simp
    simp only [hF,hW,one_mul,lintegral_const,measure_univ,mul_one,hvol,complexWishartSquareDensityConstant]
  | succ k ih =>
    let C := complexWishartSquareDensityConstant k
    let E := hermitianMatrixCoordinateSplitEquiv k
    let ν := Measure.pi (fun _ : Fin k ↦ circularGaussian (1/2))
    let G (y : HermitianMatrixCoordinates (k+1)) :=
      complexWishartSquareWeight y * f (hermitianMatrixOfCoordinates y)
    have hG : Measurable G := (measurable_complexWishartSquareWeight _).mul
      (hf.comp (continuous_hermitianMatrixOfCoordinates _).measurable)
    let J (p : ℝ × ((Fin k → ℂ) × HermitianMatrixCoordinates k)) := G (E.symm p)
    have hJ : Measurable J := hG.comp E.symm.measurable
    let V (r : ℝ) (z : Fin k → ℂ) (x : HermitianMatrixCoordinates k) :=
      complexWishartSquareWeight x * f (complexWishartSchurExtension r z (hermitianMatrixOfCoordinates x))
    have hV (r : ℝ) : Measurable (fun p : (Fin k → ℂ) × HermitianMatrixCoordinates k ↦ V r p.1 p.2) := by
      have hi : Measurable (fun p : (Fin k → ℂ) × HermitianMatrixCoordinates k ↦
        (r,(p.1,hermitianMatrixOfCoordinates p.2))) :=
        measurable_const.prodMk (measurable_fst.prodMk
          ((continuous_hermitianMatrixOfCoordinates k).measurable.comp measurable_snd))
      exact ((measurable_complexWishartSquareWeight _).comp measurable_snd).mul
        ((hf.comp (continuous_complexWishartSchurExtension k).measurable).comp hi)
    let B (r : ℝ) := ∫⁻ z, ∫⁻ x, J (r,(z,x))
    have hB : Measurable B := by
      let H (r : ℝ) := ∫⁻ p, J (r,p)
      have hH : Measurable H := hJ.lintegral_prod_right'
      have hEq : H = B := by
        funext r
        exact lintegral_prod _ ((hJ.comp (measurable_const.prodMk measurable_id)).aemeasurable)
      rwa [hEq] at hH
    have hPull : (∫⁻ y, G y) = ∫⁻ r, B r := by
      rw [(volume_preserving_hermitianMatrixCoordinateSplitEquiv k).symm E |>.lintegral_map_equiv G E.symm]
      rw [show (volume : Measure (ℝ × ((Fin k → ℂ) × HermitianMatrixCoordinates k))) =
        (volume : Measure ℝ).prod volume from rfl,lintegral_prod J hJ.aemeasurable]
      apply lintegral_congr
      intro r
      exact lintegral_prod _ ((hJ.comp (measurable_const.prodMk measurable_id)).aemeasurable)
    let c := (k.factorial : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((Real.pi⁻¹)^k)
    have hc : c ≠ ⊤ := ENNReal.mul_ne_top
      (ENNReal.inv_ne_top.mpr (by exact_mod_cast Nat.factorial_ne_zero k)) ENNReal.ofReal_ne_top
    have hC := complexWishartSquareDensityConstant_ne_top k
    rw [lintegral_complexWishartLaw_schur k k hf]
    have hIH (r : ℝ) (z : Fin k → ℂ) :
        (∫⁻ A, f (complexWishartSchurExtension r z A) ∂complexWishartLaw k k) = C * ∫⁻ x, V r z x := by
      let j (A : Matrix (Fin k) (Fin k) ℂ) := (r,(z,A))
      have hj : Measurable j := measurable_const.prodMk (measurable_const.prodMk measurable_id)
      exact ih ((hf.comp (continuous_complexWishartSchurExtension k).measurable).comp hj)
    have hStep (r : ℝ) :
        (∫⁻ z, ∫⁻ A, f (complexWishartSchurExtension r z A)
          ∂complexWishartLaw k k ∂ν) = C * ∫⁻ z, (∫⁻ x, V r z x) ∂ν := by
      simp_rw [hIH]
      exact lintegral_const_mul' _ _ hC
    change (∫⁻ r, (∫⁻ z, ∫⁻ A, f (complexWishartSchurExtension r z A)
          ∂complexWishartLaw k k ∂ν) ∂gammaMeasure (k+1) 1) = (c*C)*∫⁻ y, G y
    rw [lintegral_congr hStep]
    rw [hPull,lintegral_const_mul' _ _ hC,mul_comm c C,mul_assoc]
    congr 1
    rw [← lintegral_const_mul _ hB]
    let I (r : ℝ) := ∫⁻ z, ∫⁻ x, V r z x ∂volume ∂ν
    have hI : Measurable I := by
      let P (p : ℝ × ((Fin k → ℂ) × HermitianMatrixCoordinates k)) := V p.1 p.2.1 p.2.2
      have hPair : Measurable (fun p : ℝ × ((Fin k → ℂ) × HermitianMatrixCoordinates k) ↦
        (p.1,(p.2.1,hermitianMatrixOfCoordinates p.2.2))) :=
        measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
          ((continuous_hermitianMatrixOfCoordinates k).measurable.comp (measurable_snd.comp measurable_snd)))
      have hP : Measurable P := ((measurable_complexWishartSquareWeight _).comp
        (measurable_snd.comp measurable_snd)).mul
          ((hf.comp (continuous_complexWishartSchurExtension k).measurable).comp hPair)
      let Q (p : (ℝ × (Fin k → ℂ)) × HermitianMatrixCoordinates k) := P (p.1.1,(p.1.2,p.2))
      have hQ : Measurable Q := hP.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      have hIn := hQ.lintegral_prod_right' (ν := (volume : Measure (HermitianMatrixCoordinates k)))
      exact hIn.lintegral_prod_right' (ν := ν)
    change (∫⁻ r, I r ∂gammaMeasure (k+1) 1) = ∫⁻ r, c * B r
    have hPDF : Measurable (gammaPDF (k+1) 1) := (measurable_gammaPDFReal (k+1) 1).ennreal_ofReal
    rw [gammaMeasure,lintegral_withDensity_eq_lintegral_mul _ hPDF hI]
    apply lintegral_congr_ae
    have h0 : ∀ᵐ r : ℝ ∂volume, r ≠ 0 := by simp [ae_iff,measure_singleton]
    filter_upwards [h0] with r hr
    change gammaPDF (k+1) 1 r * I r = c * B r
    rcases lt_or_gt_of_ne hr with hn | hp
    · rw [gammaPDF_of_neg hn,zero_mul]
      have hZero (z : Fin k → ℂ) (x : HermitianMatrixCoordinates k) : J (r,(z,x)) = 0 := by
        unfold J G E
        rw [complexWishartSquareWeight_split_eq_zero hn.le,zero_mul]
      unfold B
      simp_rw [hZero,lintegral_zero,mul_zero]
    · have hD : Measurable (fun z : Fin k → ℂ ↦ ∫⁻ x, V r z x) :=
        (hV r).lintegral_prod_right'
      have hGet : I r = ENNReal.ofReal ((Real.pi⁻¹)^k) *
          ∫⁻ z : Fin k → ℂ, ENNReal.ofReal (Real.exp (-directionLengthSq z)) * ∫⁻ x, V r z x := by
        have hRad : Measurable (fun v : Fin k → ℂ ↦
            ENNReal.ofReal ((Real.pi⁻¹)^Fintype.card (Fin k)*Real.exp (-directionLengthSq v))) :=
          ((continuous_const.mul (Real.continuous_exp.comp continuous_directionLengthSq.neg)).measurable).ennreal_ofReal
        unfold I ν
        rw [standardGaussianPi_eq_radial,lintegral_withDensity_eq_lintegral_mul _ hRad hD]
        simp only [Fintype.card_fin,Pi.mul_apply,ENNReal.ofReal_mul (by positivity : 0 ≤ (Real.pi⁻¹)^k),mul_assoc]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rw [hGet,gammaPDF_natShape_one hp.le]
      have hB' := lintegral_complexWishartSquareWeight_split hf hp
      change B r = _ at hB'
      rw [hB']
      let A := (k.factorial : ℝ≥0∞)⁻¹
      let D := ENNReal.ofReal (r^k * Real.exp (-r))
      let P := ENNReal.ofReal ((Real.pi⁻¹)^k)
      let K := ∫⁻ z : Fin k → ℂ, ENNReal.ofReal (Real.exp (-directionLengthSq z)) * ∫⁻ x, V r z x
      change (A * D) * (P * K) = (A * P) * (D * K)
      ac_rfl

end NHBandPoisson
