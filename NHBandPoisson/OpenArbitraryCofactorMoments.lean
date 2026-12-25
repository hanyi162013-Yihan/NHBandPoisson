module

public import NHBandPoisson.OpenKernelNormalizedLocal
public import NHBandPoisson.OpenRightCofactorComparison

/-! Row moments of a normalized path cofactor with any one output row removed. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal BigOperators Matrix ComplexConjugate

namespace NHBandPoisson

variable {W n : ℕ}

noncomputable def openArbitraryNormalizedAffineRow (a : Fin W) (d : Site W (n+1)) (z : ℂ) (μ : Fin (n+1) → ℝ)
    (r : Site W (n+1)) (y : OpenKernelActive r → ℂ) (c : Site W (n+1)) : ℂ :=
  if r=d then (Pi.single (Fin.last n,a) (1:ℂ) : BandVector W (n+1)) c else
    openPathSelectColumn a μ r c (kernelCofactorAffineRow z (alignedVector a μ) (Fin.last n,a) d r y)

/-- The normalized cofactor rows are still affine functions of disjoint
independent Gaussian input rows. -/
theorem normalizedOpenCofactor_eq_arbitraryRows (a : Fin W) (d : Site W (n+1)) (z : ℂ) (μ : Fin (n+1) → ℝ)
    (hμ : ∀ b, 0 < μ b) (y : OpenKernelRows W (n+1)) :
    let R := openKernelFullResidual (alignedVector a μ) (shiftedBandMatrix (assembleOpenKernelRowsFull y) z)
    (R * openPathAmplitudeBasis a μ * openKernelStandardize a).updateRow d
      (Pi.single (Fin.last n,a) 1) = Matrix.of (fun r ↦ openArbitraryNormalizedAffineRow a d z μ r (y r)) := by
  let v := alignedVector a μ
  let A := shiftedBandMatrix (assembleOpenKernelRowsFull y) z
  let R := openKernelFullResidual v A
  let i : Site W (n+1) := (Fin.last n,a)
  let j : Site W (n+1) := d
  let p : BandVector W (n+1) := Pi.single i 1
  have hA (r c : Site W (n+1)) (h : ¬OpenAdjacent r.1 c.1) : A r c = 0 := by
    have hn : r ≠ c := fun e ↦ h (Or.inl (congrArg Prod.fst e))
    simp [A,shiftedBandMatrix,assembleOpenKernelRowsFull,h,hn]
  have hR : R *ᵥ alignedVector a μ = 0 := by
    apply openKernelFullResidual_mulVec_eq_zero _ _ hA
    intro b
    have hb : OpenAdjacent b ((b,a) : Site W (n+1)).1 := Or.inl rfl
    have hnorm : ‖openKernelInput v b (b,a)‖^2 = μ b := by
      simp only [openKernelInput,ite_eq_left hb,v,alignedVector,Pi.single_eq_same,Complex.norm_real,
        Real.norm_eq_abs,sq_abs,Real.sq_sqrt (hμ b).le]
    apply (hμ b).trans_le
    rw [← hnorm]
    exact Finset.single_le_sum (f := fun c : Site W (n+1) ↦ ‖openKernelInput v b c‖^2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (b,a))
  have hraw : R.updateRow j p = Matrix.of (fun r ↦ kernelCofactorAffineRow z v i j r (y r)) :=
    openKernelFullResidual_updateRow_eq_affine z v i j y
  change (R * openPathAmplitudeBasis a μ * openKernelStandardize a).updateRow j p = _
  ext r c
  by_cases hd : r=j
  · subst r
    simp [openArbitraryNormalizedAffineRow,p,j,i]
  change (_ : BandMatrix W (n+1)).updateRow j p r c = openArbitraryNormalizedAffineRow a d z μ r (y r) c
  rw [openArbitraryNormalizedAffineRow,ite_eq_right hd]
  change (_ : BandMatrix W (n+1)).updateRow j p r c =
    openPathSelectColumn a μ r c (kernelCofactorAffineRow z v i j r (y r))
  have hr (b : Site W (n+1)) :
      (R.updateRow j p) r b = kernelCofactorAffineRow z v i j r (y r) b :=
    congrArg (fun B : BandMatrix W (n+1) ↦ B r b) hraw
  have he : kernelCofactorAffineRow z v i j r (y r) = (R.updateRow j p) r :=
    funext fun b ↦ (hr b).symm
  rw [he,Matrix.updateRow_ne hd,Matrix.updateRow_ne hd]
  exact mul_openPath_normalized_eq_select R a μ hR (fun r c h ↦
    openKernelFullResidual_off_support v A (hA r c h) h) r c

noncomputable def openArbitraryNormalizedMoment (a : Fin W) (d : Site W (n+1)) (z : ℂ)
    (μ : Fin (n+1) → ℝ) (r : Site W (n+1)) : BandMatrix W (n+1) :=
  if r=d then coordinateMoment (Fin.last n,a) 1 else Matrix.of fun c e ↦
    match openPathColumnSource a μ r c, openPathColumnSource a μ r e with
    | some (j,s), some (l,t) => (s : ℂ) * (t : ℂ) *
        kernelCofactorRowSecondMoment z (alignedVector a μ) (Fin.last n,a) d r j l
    | _, _ => 0

theorem integrable_openArbitraryNormalizedAffineRow (a : Fin W) (d : Site W (n+1)) (z : ℂ) (μ : Fin (n+1) → ℝ)
    (r c e : Site W (n+1)) :
    Integrable (fun y ↦ openArbitraryNormalizedAffineRow a d z μ r y c *
      conj (openArbitraryNormalizedAffineRow a d z μ r y e)) (openKernelGaussianRows r) := by
  let row := kernelCofactorAffineRow z (alignedVector a μ) (Fin.last n,a) d r
  have ha (j l : Site W (n+1)) : Integrable (fun y ↦ row y j * conj (row y l)) (openKernelGaussianRows r) :=
    integrable_gaussianRowAffine_mul_conj (6 * (W : ℝ≥0))⁻¹ _ _ _ _
  by_cases hd : r=d
  · letI : IsFiniteMeasure (openKernelGaussianRows r) := by
      unfold openKernelGaussianRows
      infer_instance
    simpa only [openArbitraryNormalizedAffineRow,ite_eq_left hd] using
      (integrable_const (μ := openKernelGaussianRows r)
        ((Pi.single (Fin.last n,a) (1:ℂ) : BandVector W (n+1)) c *
         conj ((Pi.single (Fin.last n,a) (1:ℂ) : BandVector W (n+1)) e)))
  simp only [openArbitraryNormalizedAffineRow,ite_eq_right hd,openPathSelectColumn]
  change Integrable (fun y ↦ (match openPathColumnSource a μ r c with
      | none => 0 | some (j,s) => (s : ℂ) * row y j) *
    conj (match openPathColumnSource a μ r e with
      | none => 0 | some (l,t) => (t : ℂ) * row y l)) _
  cases hc : openPathColumnSource a μ r c with
  | none => simp
  | some p =>
    rcases p with ⟨j,s⟩
    cases he : openPathColumnSource a μ r e with
    | none => simp
    | some q =>
      rcases q with ⟨l,t⟩
      simp only [map_mul,Complex.conj_ofReal]
      simpa only [mul_assoc,mul_left_comm,mul_comm] using (ha j l).const_mul ((s : ℂ) * (t : ℂ))

theorem integral_openArbitraryNormalizedAffineRow (a : Fin W) (d : Site W (n+1)) (z : ℂ) (μ : Fin (n+1) → ℝ)
    (r c e : Site W (n+1)) :
    (∫ y, openArbitraryNormalizedAffineRow a d z μ r y c *
      conj (openArbitraryNormalizedAffineRow a d z μ r y e) ∂openKernelGaussianRows r) =
      openArbitraryNormalizedMoment a d z μ r c e := by
  let row := kernelCofactorAffineRow z (alignedVector a μ) (Fin.last n,a) d r
  have ha (j l : Site W (n+1)) : (∫ y, row y j * conj (row y l) ∂openKernelGaussianRows r) =
      kernelCofactorRowSecondMoment z (alignedVector a μ) (Fin.last n,a) d r j l := by
    unfold row kernelCofactorAffineRow openKernelGaussianRows kernelCofactorRowSecondMoment
    rw [integral_gaussianRowAffine_mul_conj]
    simp
  by_cases hd : r=d
  · by_cases hc : c=(Fin.last n,a) <;> by_cases he : e=(Fin.last n,a) <;>
      simp [openArbitraryNormalizedAffineRow,openArbitraryNormalizedMoment,hd,hc,he,
        coordinateMoment,openKernelGaussianRows]
  simp only [openArbitraryNormalizedAffineRow,openPathSelectColumn,openArbitraryNormalizedMoment,
    ite_eq_right hd,Matrix.of_apply]
  cases hc : openPathColumnSource a μ r c with
  | none => simp
  | some p =>
    rcases p with ⟨j,s⟩
    cases he : openPathColumnSource a μ r e with
    | none => simp
    | some q =>
      rcases q with ⟨l,t⟩
      simp only [map_mul,Complex.conj_ofReal]
      change (∫ y, ((s : ℂ) * row y j) * ((t : ℂ) * conj (row y l)) ∂openKernelGaussianRows r) = _
      simp_rw [show ∀ (x y : ℂ), ((s : ℂ)*x)*((t : ℂ)*y) = ((s : ℂ)*(t : ℂ))*(x*y) by
        intro x y; ring]
      rw [integral_const_mul,ha]

theorem openArbitraryNormalizedMoment_anchor (a : Fin W) (d : Site W (n+1)) (z : ℂ)
    (μ : Fin (n+1) → ℝ) :
    openArbitraryNormalizedMoment a d z μ d=coordinateMoment (Fin.last n,a) 1 := by
  simp [openArbitraryNormalizedMoment]

noncomputable def openArbitraryRetainedMoments (a : Fin W) (d : Site W (n+1)) (z : ℂ) (μ : Fin (n+1) → ℝ)
    (r : DeletedSite ((Fin.last n,a) : Site W (n+1))) :
    Matrix (DeletedSite ((Fin.last n,a) : Site W (n+1))) (DeletedSite ((Fin.last n,a) : Site W (n+1))) ℂ :=
  (openArbitraryNormalizedMoment a d z μ (Equiv.swap (Fin.last n,a) d r.val)).submatrix
    Subtype.val Subtype.val

theorem determinantMoment_openArbitraryRetained (a : Fin W) (d : Site W (n+1)) (z : ℂ) (μ : Fin (n+1) → ℝ) :
    determinantMoment (openArbitraryNormalizedMoment a d z μ) =
      determinantMoment (openArbitraryRetainedMoments a d z μ) :=
  determinantMoment_delete_anchor _ _ _ (openArbitraryNormalizedMoment_anchor a d z μ)

/-- The actual normalized cofactor expectation is the mixed determinant
of the retained normalized row moments. -/
theorem lintegral_openArbitraryNormalizedCofactor_eq_determinantMoment (a : Fin W) (d : Site W (n+1)) (z : ℂ)
    (μ : Fin (n+1) → ℝ) (hμ : ∀ b, 0 < μ b) :
    let R (A : BandMatrix W (n+1)) : BandMatrix W (n+1) :=
      openKernelFullResidual (alignedVector a μ) (shiftedBandMatrix A z) *
        openPathAmplitudeBasis a μ * openKernelStandardize a
    (∫⁻ A, ENNReal.ofReal (‖(R A).adjugate (Fin.last n,a) d‖^2)
      ∂openMatrixLaw W (n+1)) =
      ENNReal.ofReal (determinantMoment (openArbitraryRetainedMoments a d z μ)).re := by
  let R (A : BandMatrix W (n+1)) : BandMatrix W (n+1) :=
    openKernelFullResidual (alignedVector a μ) (shiftedBandMatrix A z) *
      openPathAmplitudeBasis a μ * openKernelStandardize a
  let i : Site W (n+1) := (Fin.last n,a)
  let j : Site W (n+1) := d
  let ν (r : Site W (n+1)) := openKernelGaussianRows r
  let : ∀ r, SigmaFinite (ν r) := fun r ↦ by
    unfold ν openKernelGaussianRows
    infer_instance
  let row := openArbitraryNormalizedAffineRow a d z μ
  let F (A : BandMatrix W (n+1)) := ENNReal.ofReal (‖(R A).adjugate i j‖^2)
  have hR : Continuous R := (((continuous_openKernelFullResidual _).comp
    (continuous_shiftedBandMatrix z)).mul continuous_const).mul continuous_const
  have hF : Measurable F := ENNReal.measurable_ofReal.comp
    (((continuous_adjugate_apply i j).comp hR).norm.pow 2).measurable
  have hI (r c e : Site W (n+1)) : Integrable (fun y ↦ row r y c * conj (row r y e)) (ν r) :=
    integrable_openArbitraryNormalizedAffineRow a d z μ r c e
  have hstep (y : OpenKernelRows W (n+1)) : F (assembleOpenKernelRowsFull y) =
      ENNReal.ofReal (‖(Matrix.of (fun r ↦ row r (y r))).det‖^2) := by
    unfold F
    rw [Matrix.adjugate_apply]
    exact congrArg (fun B : BandMatrix W (n+1) ↦ ENNReal.ofReal (‖B.det‖^2))
      (normalizedOpenCofactor_eq_arbitraryRows a d z μ hμ y)
  change (∫⁻ A, F A ∂openMatrixLaw W (n+1)) = _
  rw [openMatrixLaw_map_rowsFull,lintegral_map hF continuous_assembleOpenKernelRowsFull.measurable]
  simp_rw [hstep]
  unfold openKernelRowsLaw
  simp_rw [entryLaw_eq_circularGaussian]
  change (∫⁻ y : OpenKernelRows W (n+1), ENNReal.ofReal (‖(Matrix.of (fun r ↦ row r (y r))).det‖^2)
    ∂Measure.pi ν) = _
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_norm_det_sq_of_integrable_rowMoments ν row hI)
    (ae_of_all _ (fun _ ↦ sq_nonneg _))]
  have hr := integral_norm_det_sq_eq_determinantMoment ν row hI
  rw [integral_complex_ofReal] at hr
  have hm (r : Site W (n+1)) : Matrix.of (fun c e ↦ ∫ t, row r t c * conj (row r t e) ∂ν r) =
      openArbitraryNormalizedMoment a d z μ r := by
    ext c e
    exact integral_openArbitraryNormalizedAffineRow a d z μ r c e
  rw [← determinantMoment_openArbitraryRetained]
  apply congrArg ENNReal.ofReal
  exact congrArg Complex.re (by simpa only [hm] using hr)

theorem openArbitraryNormalizedMoment_of_sources (a : Fin W) (d : Site W (n+1)) (z : ℂ)
    (μ : Fin (n+1) → ℝ) (r c e j l : Site W (n+1)) (hr : r≠d) (s t : ℝ)
    (hc : openPathColumnSource a μ r c = some (j,s))
    (he : openPathColumnSource a μ r e = some (l,t)) :
    openArbitraryNormalizedMoment a d z μ r c e =
      (s : ℂ)*(t : ℂ)*kernelCofactorRowSecondMoment z (alignedVector a μ)
        (Fin.last n,a) d r j l := by
  simp [openArbitraryNormalizedMoment,hr,hc,he]

theorem openArbitraryNormalizedMoment_transverse (hW : 0 < W) (a : Fin W) (d : Site W (n+1)) (z : ℂ)
    (μ : Fin (n+1) → ℝ) (r c e : Site W (n+1)) (hr : r ≠ d)
    (hc : c.2≠a) (he : e.2≠a) (hS : 0 < openKernelNeighborMass (alignedVector a μ) r.1) :
    openArbitraryNormalizedMoment a d z μ r c e =
      (if c=e ∧ OpenAdjacent r.1 c.1 then 1 else 0) +
        (if c=e ∧ r=c then (3*(W : ℂ))*((‖z‖^2 : ℝ) : ℂ) else 0) := by
  have hsq : (Real.sqrt (3*W) : ℂ)*(Real.sqrt (3*W) : ℂ) = 3*(W : ℂ) := by
    rw [← Complex.ofReal_mul,← pow_two,Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  rw [openArbitraryNormalizedMoment_of_sources a d z μ r c e c e hr _ _
    (openPathColumnSource_transverse a μ r c hc) (openPathColumnSource_transverse a μ r e he),hsq,
    kernelCofactorRowSecondMoment_aligned_transverse a z μ _ _ r c e hr hc he hS,
    mul_add]
  split_ifs <;> simp [three_width_mul_entryVariance hW]

theorem openArbitraryNormalizedMoment_cross (a : Fin W) (d : Site W (n+1)) (z : ℂ)
    (μ : Fin (n+1) → ℝ) (r c e : Site W (n+1)) (hr : r ≠ d)
    (hc : ∀ j s, openPathColumnSource a μ r c = some (j,s) → j.2=a)
    (he : e.2≠a) (hS : 0 < openKernelNeighborMass (alignedVector a μ) r.1) :
    openArbitraryNormalizedMoment a d z μ r c e = 0 := by
  cases hx : openPathColumnSource a μ r c with
  | none => simp [openArbitraryNormalizedMoment,hr,hx]
  | some p =>
    rcases p with ⟨j,s⟩
    rw [openArbitraryNormalizedMoment_of_sources a d z μ r c e j e hr _ _ hx
      (openPathColumnSource_transverse a μ r e he),
      kernelCofactorRowSecondMoment_aligned_cross_zero a z μ _ _ r j e hr (hc _ _ hx) he hS,
      mul_zero]

theorem openArbitraryNormalizedMoment_eq_zero_of_noSource (a : Fin W) (d : Site W (n+1)) (z : ℂ)
    (μ : Fin (n+1) → ℝ) (r c e : Site W (n+1)) (hr : r≠d)
    (h : openPathColumnSource a μ r c = none ∨ openPathColumnSource a μ r e = none) :
    openArbitraryNormalizedMoment a d z μ r c e = 0 := by
  rcases h with h | h <;> simp [openArbitraryNormalizedMoment,hr,h]

/-- The centered part on mass-weighted outward columns is exactly the
local covariance. Only retained distinguished rows contribute a mean. -/
theorem openArbitraryNormalizedMoment_outward (hW : 0 < W) (a : Fin W) (d : Site W (n+1)) (z : ℂ)
    (μ : Fin (n+1) → ℝ) (hμ : ∀ b, 0 ≤ μ b) (r c e : Site W (n+1))
    (hr : r ≠ d) (j l : Fin (n+1)) (s t : ℝ)
    (hc : openPathColumnSource a μ r c = some ((j,a),s*Real.sqrt (3*W)*Real.sqrt (μ j)))
    (he : openPathColumnSource a μ r e = some ((l,a),t*Real.sqrt (3*W)*Real.sqrt (μ l)))
    (hj : OpenAdjacent r.1 j) (hl : OpenAdjacent r.1 l) (hjn : j≠r.1) (hln : l≠r.1)
    (hS : 0 < openKernelNeighborMass (alignedVector a μ) r.1) :
    let S := (openKernelNeighborMass (alignedVector a μ) r.1 : ℂ)
    openArbitraryNormalizedMoment a d z μ r c e =
      (s : ℂ)*(t : ℂ) * (((if j=l then (μ j : ℂ) else 0) - (μ j : ℂ)*(μ l : ℂ)/S) +
        if r.2=a then (3*(W : ℂ))*((‖z‖^2 : ℝ) : ℂ)*(μ r.1 : ℂ)*(μ j : ℂ)*(μ l : ℂ)/S^2 else 0) := by
  let v := alignedVector a μ
  let M := kernelCofactorRowSecondMoment z v (Fin.last n,a) d r
  let w := (3 : ℂ)*(W : ℂ)
  let u := (Real.sqrt (3*W) : ℂ)
  let S := (openKernelNeighborMass v r.1 : ℂ)
  have hu : u*u=w := by
    unfold u w
    rw [← Complex.ofReal_mul,← pow_two,Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  have hmul : (s : ℂ)*u*(Real.sqrt (μ j) : ℂ)*((t : ℂ)*u*(Real.sqrt (μ l) : ℂ))*M (j,a) (l,a) =
      (s : ℂ)*(t : ℂ)*w*((Real.sqrt (μ j) : ℂ)*(Real.sqrt (μ l) : ℂ)*M (j,a) (l,a)) := by
    rw [← hu]
    ring
  dsimp only
  rw [openArbitraryNormalizedMoment_of_sources a d z μ r c e _ _ hr _ _ hc he]
  push_cast only [Complex.ofReal_mul]
  change (s : ℂ)*u*(Real.sqrt (μ j) : ℂ)*((t : ℂ)*u*(Real.sqrt (μ l) : ℂ))*M (j,a) (l,a) = _
  rw [hmul, kernelCofactorRowSecondMoment_weighted_outward a z μ hμ _ _ r hr j l hj hl hjn hln hS]
  set V := (if j=l then (μ j : ℂ) else 0) - (μ j : ℂ)*(μ l : ℂ)/S
  have hv : w*(entryVariance W : ℂ)=1 := three_width_mul_entryVariance hW
  change (s : ℂ)*(t : ℂ)*w*((entryVariance W : ℂ)*V + _) = _
  rw [mul_assoc ((s : ℂ)*(t : ℂ)),mul_add,← mul_assoc w, hv,one_mul]
  congr 1
  split_ifs
  · dsimp only [w]; ring
  · simp

end NHBandPoisson
