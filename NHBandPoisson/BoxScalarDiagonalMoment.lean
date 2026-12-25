module

public import NHBandPoisson.ScalarDiagonalSchur

/-! Average the diagonal of the inverse of a prescribed principal
submatrix while keeping all other scalar entries fixed. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ} {J : Type*} [Fintype J] [DecidableEq J]

def scalarDiagonalExteriorEq (a : Site W ℓ) (A B : BandMatrix W ℓ) : Prop :=
  ∀ j k, j≠a ∨ k≠a → A j k=B j k

def scalarDiagonalEntryEmbedding (P : BoxEntrySupport W ℓ) (a : Site W ℓ) (hP : P (a,a)) :
    Unit ↪ SupportedBoxEntry P :=
  ⟨fun _ ↦ ⟨(a,a),hP⟩,fun _ _ _ ↦ Subsingleton.elim _ _⟩

theorem scalarDiagonalEntryEmbedding_exteriorEq (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (a : Site W ℓ) (hP : P (a,a)) (d d' : Unit → ℂ)
    (x : EntryEmbeddingExterior (scalarDiagonalEntryEmbedding P a hP) → ℂ) :
    scalarDiagonalExteriorEq a
      (assembleSupportedBox P ((entrySplitEmbedding (scalarDiagonalEntryEmbedding P a hP)).symm (d,x)))
      (assembleSupportedBox P ((entrySplitEmbedding (scalarDiagonalEntryEmbedding P a hP)).symm (d',x))) := by
  intro j k hjk
  by_cases hp : P (j,k)
  · simp only [assembleSupportedBox,dite_eq_left hp]
    let E := scalarDiagonalEntryEmbedding P a hP
    let t : SupportedBoxEntry P := ⟨(j,k),hp⟩
    have ht : t∉Set.range E := by
      rintro ⟨u,hu⟩
      have he := congrArg Subtype.val hu
      change (a,a)=(j,k) at he
      rcases hjk with hj | hk
      · exact hj (congrArg Prod.fst he).symm
      · exact hk (congrArg Prod.snd he).symm
    let u : EntryEmbeddingExterior E := ⟨t,ht⟩
    exact (entrySplitEmbedding_symm_apply_outside E d x u).trans
      (entrySplitEmbedding_symm_apply_outside E d' x u).symm
  · simp only [assembleSupportedBox,dite_eq_right hp]

def shiftedPrincipalSubmatrix (e : J ↪ Site W ℓ) (z : ℂ) (A : BandMatrix W ℓ) : Matrix J J ℂ :=
  A.submatrix e e-z • 1

omit [Fintype J] in
theorem continuous_shiftedPrincipalSubmatrix (e : J ↪ Site W ℓ) (z : ℂ) :
    Continuous (shiftedPrincipalSubmatrix e z) :=
  (continuous_id.matrix_submatrix e e).sub continuous_const

theorem lintegral_supportedScalarDiagonal_weighted_le
    (P : BoxEntrySupport W ℓ) [DecidablePred P] (hW : 0<W)
    (e : J ↪ Site W ℓ) (i : J) (hP : P (e i,e i)) (z : ℂ) {p : ℝ} (hp : 0<p) (hp' : p<1)
    (hDet : ∀ᵐ A ∂supportedBoxLaw P, (shiftedPrincipalSubmatrix e z A).det≠0 ∧
      (scalarPrincipalMinor (shiftedPrincipalSubmatrix e z A) i).det≠0)
    (g : BandMatrix W ℓ → ℝ≥0∞) (hg : Measurable g)
    (hExt : ∀ A B, scalarDiagonalExteriorEq (e i) A B → g A=g B) :
    (∫⁻ A, ENNReal.ofReal ((‖(shiftedPrincipalSubmatrix e z A)⁻¹ i i‖^2)^p)*g A ∂supportedBoxLaw P)≤
      scalarGaussianInverseBound W p*∫⁻ A, g A ∂supportedBoxLaw P := by
  let T := shiftedPrincipalSubmatrix e z
  let S (A : BandMatrix W ℓ) := scalarSchurShift (T A) i-z
  let F (A : BandMatrix W ℓ) := ENNReal.ofReal ((‖(A (e i) (e i)+S A)⁻¹‖^2)^p)
  have hT : Measurable T := (continuous_shiftedPrincipalSubmatrix e z).measurable
  have hS : Measurable S := ((measurable_scalarSchurShift i).comp hT).sub_const z
  have hVal : Measurable (fun A : BandMatrix W ℓ ↦ A (e i) (e i)+S A) :=
    (measurable_id.eval_matrix (i := e i) (j := e i)).add hS
  have hF : Measurable F :=
    ENNReal.measurable_ofReal.comp ((measurable_realRpow_const p).comp (hVal.inv.norm.pow_const 2))
  have hAE : (fun A ↦ ENNReal.ofReal ((‖(T A)⁻¹ i i‖^2)^p)*g A)
      =ᵐ[supportedBoxLaw P] fun A ↦ F A*g A := by
    filter_upwards [hDet] with A hA
    have hVal' : T A i i=A (e i) (e i)-z := by simp [T,shiftedPrincipalSubmatrix]
    have hEq : T A i i+scalarSchurShift (T A) i=A (e i) (e i)+S A := by
      rw [hVal']
      unfold S
      abel
    rw [inv_diagonal_eq_scalarSchur _ i hA.1 hA.2,hEq]
  let E := scalarDiagonalEntryEmbedding P (e i) hP
  let R (d : Unit → ℂ) (x : EntryEmbeddingExterior E → ℂ) :=
    assembleSupportedBox P ((entrySplitEmbedding E).symm (d,x))
  let ν := Measure.pi (fun _ : Unit ↦ entryLaw W)
  have hOutside (d d' : Unit → ℂ) (x : EntryEmbeddingExterior E → ℂ) :
      scalarDiagonalExteriorEq (e i) (R d x) (R d' x) :=
    scalarDiagonalEntryEmbedding_exteriorEq P (e i) hP d d' x
  have hB (x : EntryEmbeddingExterior E → ℂ) :
      (∫⁻ d, F (R d x) ∂ν)≤scalarGaussianInverseBound W p := by
    let M := S (R (fun _ ↦ 0) x)
    let H (d : ℂ) := ENNReal.ofReal ((‖(d+M)⁻¹‖^2)^p)
    have hH : Measurable H := ENNReal.measurable_ofReal.comp
      ((measurable_realRpow_const p).comp ((measurable_id.add_const M).inv.norm.pow_const 2))
    calc
      _ = ∫⁻ d, H (d ()) ∂ν := by
        apply lintegral_congr
        intro d
        have hS' : S (R d x)=M := by
          unfold S M
          congr 1
          apply scalarSchurShift_eq_of_exterior i
          intro a b hab
          have hj : e a≠e i ∨ e b≠e i := hab.imp (fun ha he ↦ ha (e.injective he)) (fun hb he ↦ hb (e.injective he))
          simp only [T,shiftedPrincipalSubmatrix,Matrix.sub_apply,Matrix.submatrix_apply,
            hOutside d (fun _ ↦ 0) x (e a) (e b) hj]
        have hD : R d x (e i) (e i)=d () := by
          unfold R assembleSupportedBox
          rw [dite_eq_left hP]
          exact entrySplitEmbedding_symm_apply_inside E d x ()
        unfold F H
        rw [hS',hD]
      _ = ∫⁻ d, H d ∂entryLaw W :=
        (measurePreserving_eval (μ := fun _ : Unit ↦ entryLaw W) ()).lintegral_comp hH
      _ ≤ _ := lintegral_entryLaw_shiftedInverse_le hW M hp hp'
  change (∫⁻ A, ENNReal.ofReal ((‖(T A)⁻¹ i i‖^2)^p)*g A ∂supportedBoxLaw P)≤_
  rw [lintegral_congr_ae hAE]
  unfold supportedBoxLaw
  rw [lintegral_map (show Measurable (fun A ↦ F A*g A) from hF.mul hg)
      (continuous_assembleSupportedBox P).measurable,
    lintegral_map hg (continuous_assembleSupportedBox P).measurable]
  exact lintegral_entrySplit_weighted_le E (entryLaw W) _
    (F ∘ assembleSupportedBox P) (g ∘ assembleSupportedBox P)
    (hF.comp (continuous_assembleSupportedBox P).measurable)
    (hg.comp (continuous_assembleSupportedBox P).measurable) hB
    (fun d d' x ↦ hExt _ _ (hOutside d d' x))

omit [Fintype J] in
theorem scalarPrincipalMinor_shiftedPrincipalSubmatrix (e : J ↪ Site W ℓ) (i : J) (z : ℂ)
    (A : BandMatrix W ℓ) :
    scalarPrincipalMinor (shiftedPrincipalSubmatrix e z A) i =
      shiftedPrincipalSubmatrix ((Function.Embedding.subtype (fun k : J ↦ k≠i)).trans e) z A := by
  ext a b
  simp [scalarPrincipalMinor,shiftedPrincipalSubmatrix,Matrix.one_apply,Subtype.val_injective.eq_iff]

theorem ae_openScalarPrincipalSubmatrix_det_ne_zero (hW : 0<W) (e : J ↪ Site W ℓ) (i : J) (z : ℂ) :
    ∀ᵐ A ∂openMatrixLaw W ℓ, (shiftedPrincipalSubmatrix e z A).det≠0 ∧
      (scalarPrincipalMinor (shiftedPrincipalSubmatrix e z A) i).det≠0 := by
  let j := (Function.Embedding.subtype (fun k : J ↦ k≠i)).trans e
  filter_upwards [ae_open_det_shift_submatrix_ne_zero hW e z,ae_open_det_shift_submatrix_ne_zero hW j z] with A hA hD
  exact ⟨hA,by rw [scalarPrincipalMinor_shiftedPrincipalSubmatrix]; exact hD⟩

theorem lintegral_openScalarDiagonal_weighted_le (hW : 0<W)
    (e : J ↪ Site W ℓ) (i : J) (z : ℂ) {p : ℝ} (hp : 0<p) (hp' : p<1)
    (g : BandMatrix W ℓ → ℝ≥0∞) (hg : Measurable g)
    (hExt : ∀ A B, scalarDiagonalExteriorEq (e i) A B → g A=g B) :
    (∫⁻ A, ENNReal.ofReal ((‖(shiftedPrincipalSubmatrix e z A)⁻¹ i i‖^2)^p)*g A ∂openMatrixLaw W ℓ)≤
      scalarGaussianInverseBound W p*∫⁻ A, g A ∂openMatrixLaw W ℓ :=
  lintegral_supportedScalarDiagonal_weighted_le (fun v ↦ OpenAdjacent v.1.1 v.2.1) hW e i
    (Or.inl rfl) z hp hp' (ae_openScalarPrincipalSubmatrix_det_ne_zero hW e i z) g hg hExt

end NHBandPoisson
