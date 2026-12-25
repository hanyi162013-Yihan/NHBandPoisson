module

public import NHBandPoisson.CrossoverArcPencilMixedReadout
public import NHBandPoisson.TraceShiftLaw
public import NHBandPoisson.CircularGaussianProductAtomless

/-! The diagonal Gaussian along the arc indicator is independent of
the centered matrix and translates the entire arc-pencil spectrum. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Polynomial ProbabilityTheory
open scoped BigOperators NNReal ComplexConjugate

namespace NHBandPoisson

variable {W l : ℕ}

def crossoverArcDiagonalIndicator (arc : Finset (Fin l)) (i : Site W l) : ℂ :=
  if i.1∈arc then 1 else 0

def crossoverArcShiftCoefficients (arc : Finset (Fin l)) (i : Site W l) : ℂ :=
  ((∑ j : Site W l,‖crossoverArcDiagonalIndicator arc j‖^2 : ℝ):ℂ)⁻¹*
    crossoverArcDiagonalIndicator arc i

def crossoverArcDiagonalShift (arc : Finset (Fin l)) (d : BandVector W l) : ℂ :=
  gaussianRowAction (crossoverArcShiftCoefficients arc) d

def crossoverArcCenteredDiagonal (arc : Finset (Fin l)) (d : BandVector W l) : BandVector W l :=
  gaussianRowResidual (crossoverArcDiagonalIndicator arc) d

theorem crossoverArcCenteredDiagonal_add_shift (arc : Finset (Fin l)) (d : BandVector W l)
    (i : Site W l) : crossoverArcCenteredDiagonal arc d i+
      crossoverArcDiagonalShift arc d*crossoverArcDiagonalIndicator arc i=d i := by
  let b : Site W l→ℂ := crossoverArcDiagonalIndicator arc
  let c : ℂ := ((∑ j : Site W l,‖b j‖^2 : ℝ):ℂ)⁻¹
  have he : crossoverArcDiagonalShift arc d=c*gaussianRowAction b d := by
    simp only [crossoverArcDiagonalShift,crossoverArcShiftCoefficients,gaussianRowAction,c,b,Finset.mul_sum,mul_assoc]
  have hConj : conj (b i)=b i := by unfold b crossoverArcDiagonalIndicator; split <;> simp
  rw [he]
  change d i-(conj (b i)/((∑ j,‖b j‖^2 : ℝ):ℂ))*gaussianRowAction b d+
    c*gaussianRowAction b d*b i=d i
  rw [hConj,div_eq_mul_inv]
  unfold c
  ring

def crossoverArcGaussianShiftVariance (W : ℕ) (arc : Finset (Fin l)) : ℝ≥0 :=
  gaussianRowActionVariance ((6*(W:ℝ≥0))⁻¹) (crossoverArcShiftCoefficients (W:=W) arc)

theorem crossoverArcGaussianShiftVariance_pos (arc : Finset (Fin l)) (hW : 0<W)
    (hArc : arc.Nonempty) : 0<crossoverArcGaussianShiftVariance W arc := by
  have hW' : (0:ℝ≥0)<W := by exact_mod_cast hW
  apply gaussianRowActionVariance_pos (by positivity)
  obtain ⟨j,hj⟩ := hArc
  let i : Site W l := (j,⟨0,hW⟩)
  have hi : crossoverArcDiagonalIndicator arc i=1 := by simp [i,crossoverArcDiagonalIndicator,hj]
  have hPos : 0<∑ i' : Site W l,‖crossoverArcDiagonalIndicator arc i'‖^2 := by
    have h := Finset.single_le_sum (f:=fun k : Site W l ↦ ‖crossoverArcDiagonalIndicator arc k‖^2)
      (fun k _ ↦ sq_nonneg _) (Finset.mem_univ i)
    rw [hi,norm_one,one_pow] at h
    positivity
  refine ⟨i,?_⟩
  rw [crossoverArcShiftCoefficients,hi,mul_one]
  exact inv_ne_zero (by exact_mod_cast hPos.ne')

theorem map_crossoverArcShift_div (W : ℕ) (arc : Finset (Fin l)) (ε : ℂ) :
    (circularGaussian (crossoverArcGaussianShiftVariance W arc)).map (fun s ↦ s/ε)=
      circularGaussian (crossoverArcGaussianShiftVariance W arc*‖ε⁻¹‖₊^2) := by
  simpa only [div_eq_mul_inv,mul_comm] using
    circularGaussian_map_mul_const (crossoverArcGaussianShiftVariance W arc) ε⁻¹

def crossoverArcCenteredDiagonalLaw (W : ℕ) (arc : Finset (Fin l)) : Measure (BandVector W l) :=
  (diagonalLaw W l).map (crossoverArcCenteredDiagonal arc)

def crossoverArcCenteredMatrixLaw (W : ℕ) (arc : Finset (Fin l)) : Measure (BandMatrix W l) :=
  ((crossoverArcCenteredDiagonalLaw W arc).prod (offDiagonalLaw W l)).map splitAssemble

instance (W : ℕ) (arc : Finset (Fin l)) : IsProbabilityMeasure (crossoverArcCenteredDiagonalLaw W arc) := by
  unfold crossoverArcCenteredDiagonalLaw
  infer_instance

instance (W : ℕ) (arc : Finset (Fin l)) : IsProbabilityMeasure (crossoverArcCenteredMatrixLaw W arc) := by
  unfold crossoverArcCenteredMatrixLaw
  infer_instance

theorem crossoverArcDiagonalLaw_map_shift_centered (arc : Finset (Fin l)) (hW : 0<W)
    (hArc : arc.Nonempty) :
    (diagonalLaw W l).map (fun d ↦ (crossoverArcDiagonalShift arc d,crossoverArcCenteredDiagonal arc d))=
      (circularGaussian (crossoverArcGaussianShiftVariance W arc)).prod (crossoverArcCenteredDiagonalLaw W arc) := by
  let b : Site W l→ℂ := crossoverArcDiagonalIndicator arc
  let c : ℂ := ((∑ j : Site W l,‖b j‖^2 : ℝ):ℂ)⁻¹
  obtain ⟨j,hj⟩ := hArc
  have hPos : 0<∑ i : Site W l,‖b i‖^2 := by
    let i : Site W l := (j,⟨0,hW⟩)
    have h := Finset.single_le_sum (f:=fun k : Site W l ↦ ‖b k‖^2)
      (fun k _ ↦ sq_nonneg _) (Finset.mem_univ i)
    exact (by simp [i,b,crossoverArcDiagonalIndicator,hj] : 0<‖b i‖^2).trans_le h
  have hIndep : IndepFun (gaussianRowAction b) (crossoverArcCenteredDiagonal arc) (diagonalLaw W l) := by
    unfold diagonalLaw crossoverArcCenteredDiagonal
    simp_rw [entryLaw_eq_circularGaussian]
    exact indepFun_gaussianRowAction_residual ((6*(W:ℝ≥0))⁻¹) b hPos
  have hScale : (fun z : ℂ ↦ c*z) ∘ gaussianRowAction b=crossoverArcDiagonalShift arc := by
    funext d
    simp only [Function.comp_apply,crossoverArcDiagonalShift,crossoverArcShiftCoefficients,
      gaussianRowAction,c,b,Finset.mul_sum,mul_assoc]
  have hJoint := hIndep.comp ((continuous_const.mul continuous_id : Continuous (fun z : ℂ ↦ c*z)).measurable)
    (measurable_id (α:=BandVector W l))
  change IndepFun ((fun z : ℂ ↦ c*z) ∘ gaussianRowAction b) (id ∘ crossoverArcCenteredDiagonal arc)
    (diagonalLaw W l) at hJoint
  rw [hScale,Function.id_comp] at hJoint
  have hShift : (diagonalLaw W l).map (crossoverArcDiagonalShift arc)=
      circularGaussian (crossoverArcGaussianShiftVariance W arc) := by
    unfold diagonalLaw crossoverArcDiagonalShift crossoverArcGaussianShiftVariance
    simp_rw [entryLaw_eq_circularGaussian]
    exact map_gaussianRowAction_circularGaussian _ _
  have hM : Measurable (crossoverArcDiagonalShift (W:=W) arc) :=
    (continuous_gaussianRowAction _).measurable
  have hR : Measurable (crossoverArcCenteredDiagonal (W:=W) arc) :=
    (continuous_gaussianRowResidual _).measurable
  rw [hJoint.map_prod_eq_prod_map_map hM.aemeasurable hR.aemeasurable,hShift,crossoverArcCenteredDiagonalLaw]

def crossoverArcAddGaussianShift (arc : Finset (Fin l)) (x : ℂ × BandMatrix W l) : BandMatrix W l :=
  x.2+x.1 • crossoverRingArcProjection arc

theorem continuous_crossoverArcAddGaussianShift (arc : Finset (Fin l)) :
    Continuous (crossoverArcAddGaussianShift (W:=W) arc) :=
  continuous_snd.add (continuous_fst.smul continuous_const)

theorem matrixLaw_eq_map_independent_crossoverArcShift (arc : Finset (Fin l)) (hW : 0<W)
    (hArc : arc.Nonempty) : matrixLaw W l=
      ((circularGaussian (crossoverArcGaussianShiftVariance W arc)).prod
        (crossoverArcCenteredMatrixLaw W arc)).map (crossoverArcAddGaussianShift arc) := by
  let D := BandVector W l
  let O := OffDiagonalEntry W l→ℂ
  let e (d : D) := (crossoverArcDiagonalShift arc d,crossoverArcCenteredDiagonal arc d)
  let E := MeasurableEquiv.prodAssoc (α:=ℂ) (β:=D) (γ:=O)
  let f : ℂ × (D × O)→ℂ × BandMatrix W l := Prod.map id splitAssemble
  let μ := (diagonalLaw W l).prod (offDiagonalLaw W l)
  have he : Measurable e := (continuous_gaussianRowAction _).measurable.prodMk
    (continuous_gaussianRowResidual _).measurable
  have hf : Measurable f := measurable_id.prodMap (continuous_splitAssemble W l).measurable
  have h₂ : (μ.map (Prod.map e id)).map E =
      (circularGaussian (crossoverArcGaussianShiftVariance W arc)).prod
        ((crossoverArcCenteredDiagonalLaw W arc).prod (offDiagonalLaw W l)) := by
    rw [← Measure.map_prod_map _ _ he measurable_id,crossoverArcDiagonalLaw_map_shift_centered arc hW hArc,
      Measure.map_id]
    exact (measurePreserving_prodAssoc _ _ _).map_eq
  have h₃ : ((μ.map (Prod.map e id)).map E).map f =
      (circularGaussian (crossoverArcGaussianShiftVariance W arc)).prod (crossoverArcCenteredMatrixLaw W arc) := by
    rw [h₂,← Measure.map_prod_map _ _ measurable_id (continuous_splitAssemble W l).measurable,
      Measure.map_id,crossoverArcCenteredMatrixLaw]
  have hA : (((crossoverArcAddGaussianShift arc ∘ f) ∘ E) ∘ Prod.map e id)=
      (splitAssemble (W:=W) (ℓ:=l)) := by
    funext x i j
    change splitAssemble (crossoverArcCenteredDiagonal arc x.1,x.2) i j+
      (crossoverArcDiagonalShift arc x.1 • crossoverRingArcProjection arc) i j=splitAssemble x i j
    by_cases h : i=j
    · subst j
      simp only [splitAssemble,crossoverRingArcProjection,Matrix.add_apply,Matrix.diagonal_apply_eq,
        Matrix.smul_apply,smul_eq_mul]
      rw [add_assoc]
      exact congrArg (assembleOffDiagonal x.2 i i+·)
        (crossoverArcCenteredDiagonal_add_shift arc x.1 i)
    · simp [splitAssemble,crossoverRingArcProjection,h]
  have hG := (continuous_crossoverArcAddGaussianShift (W:=W) arc).measurable
  rw [matrixLaw_eq_map_split,← h₃,Measure.map_map hG hf,Measure.map_map (hG.comp hf) E.measurable,
    Measure.map_map ((hG.comp hf).comp E.measurable) (he.prodMap measurable_id)]
  change μ.map splitAssemble=μ.map _
  rw [hA]

theorem crossoverRingArcPencilPolynomial_translate_shift (arc : Finset (Fin l))
    (A : BandMatrix W l) (a : Fin l→ℂ) {ε : ℂ} (hε : ε≠0) (s : ℂ) :
    crossoverRingArcPencilPolynomial arc (crossoverArcAddGaussianShift arc (s,A)) a ε=
      (crossoverRingArcPencilPolynomial arc A a ε).comp (X+Polynomial.C (-s/ε)) := by
  apply Polynomial.funext
  intro z
  rw [Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,
    eval_crossoverRingArcPencilPolynomial,eval_crossoverRingArcPencilPolynomial]
  congr 1
  ext i j
  by_cases h : i=j
  · subst j
    by_cases hi : i.1∈arc <;>
      simp [crossoverArcAddGaussianShift,crossoverRingArcProjection,Matrix.sub_apply,hi] <;>
      field_simp [hε] <;> ring
  · simp [crossoverArcAddGaussianShift,crossoverRingArcProjection,Matrix.sub_apply,
      Matrix.diagonal_apply_ne _ h]

theorem crossoverRingArcPencilPolynomial_roots_translate_shift (arc : Finset (Fin l))
    (A : BandMatrix W l) (a : Fin l→ℂ) {ε : ℂ} (hε : ε≠0) (s : ℂ) :
    (crossoverRingArcPencilPolynomial arc (crossoverArcAddGaussianShift arc (s,A)) a ε).roots=
      (crossoverRingArcPencilPolynomial arc A a ε).roots.map (fun z ↦ z+s/ε) := by
  rw [crossoverRingArcPencilPolynomial_translate_shift arc A a hε s]
  have h := Polynomial.roots_comp_C_mul_X_add_C (crossoverRingArcPencilPolynomial arc A a ε)
    1 (-s/ε) isUnit_one
  simpa only [Polynomial.C_1,one_mul,Ring.inverse_one,neg_div,sub_neg_eq_add] using h

theorem crossoverRingArcPencil_companion_translate_shift (arc : Finset (Fin l))
    (A : BandMatrix W l) (a : Fin l→ℂ) {ε : ℂ} (hε : ε≠0) (s u : ℂ) :
    crossoverArcPinnedCompanionPolynomial
      (crossoverRingArcPencilPolynomial arc (crossoverArcAddGaussianShift arc (s,A)) a ε) (u+s/ε)=
      crossoverArcPinnedCompanionPolynomial (crossoverRingArcPencilPolynomial arc A a ε) u := by
  let p := crossoverRingArcPencilPolynomial arc A a ε
  rw [crossoverRingArcPencilPolynomial_translate_shift arc A a hε s]
  change crossoverArcPinnedCompanionPolynomial (p.comp (X+Polynomial.C (-s/ε))) (u+s/ε)=
    crossoverArcPinnedCompanionPolynomial p u
  have hComp : (p.comp (X+Polynomial.C (-s/ε))).comp (X+Polynomial.C (u+s/ε))=
      p.comp (X+Polynomial.C u) := by
    apply Polynomial.funext
    intro z
    simp only [Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C]
    congr 1
    ring
  have hDer : (p.comp (X+Polynomial.C (-s/ε))).derivative.eval (u+s/ε)=p.derivative.eval u := by
    simp only [Polynomial.derivative_comp,Polynomial.derivative_add,Polynomial.derivative_X,
      Polynomial.derivative_C,add_zero,Polynomial.eval_mul,Polynomial.eval_one,mul_one,Polynomial.eval_comp,
      Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C]
    congr 1
    ring
  unfold crossoverArcPinnedCompanionPolynomial
  rw [hComp,hDer]

end NHBandPoisson
