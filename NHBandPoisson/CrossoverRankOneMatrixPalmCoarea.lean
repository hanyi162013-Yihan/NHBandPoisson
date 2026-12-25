module

public import NHBandPoisson.CrossoverRankOneComplementPalm

/-! The rank-one spectral coarea with the sampled band matrix retained. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal NNReal

namespace NHBandPoisson

variable {l k m n : ℕ}
local notation "R" => Fin 1 ⊕ Fin m
local notation "I" => Site (1+k) (l+1)
local notation "M" => BandMatrix (1+k) (l+1)
local notation "E" => SchurFlagChartCoordinates 1 m
local notation "B" => BandEigenvalueIndex (1+k) (l+1)
local notation "Z" => Fin 1 → ℂ
local notation "P" => FlagLowerEntry 1 → ℂ
local notation "U" => ComplexUnitary R

def crossoverRankOneRegressedMatrix (d : R≃I)
    (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d))
    (a : ℂ) (u : U) (y : SchurFlagSplitRows (schurFlagReindexedRingSupport d) q) :
    Matrix R R ℂ :=
  schurFlagSplitRowsMatrix _ q (schurFlagIntrinsicRegressionMap _ q
    (schurFlagUnitaryColumns u,schurFlagUpperOfSpectral (fun _ ↦ a) 0) y)

theorem measurable_crossoverRankOneRegressedMatrix (d : R≃I)
    (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d)) :
    Measurable (fun p : (U × ℂ) × SchurFlagSplitRows (schurFlagReindexedRingSupport d) q ↦
      crossoverRankOneRegressedMatrix d q p.1.2 p.1.1 p.2) := by
  have hQ : Measurable (schurFlagUnitaryColumns (k:=1) (m:=m)) :=
    (continuous_subtype_val.matrix_submatrix id Sum.inl).measurable
  have hA : Measurable (fun a : ℂ ↦ schurFlagUpperOfSpectral (fun _ : Fin 1 ↦ a) (0:P)) :=
    continuous_schurFlagUpperOfSpectral.measurable.comp
      ((Measurable.of_eval fun _ ↦ measurable_id).prodMk measurable_const)
  have hQA := (hQ.comp measurable_fst).prodMk (hA.comp measurable_snd)
  exact (measurable_schurFlagSplitRowsMatrix _ q).comp
    ((measurable_schurFlagIntrinsicRegressionMap _ q).comp
      ((hQA.comp measurable_fst).prodMk measurable_snd))

set_option maxHeartbeats 1100000 in
theorem measurable_crossoverRankOneRegressedMatrix_at_pin
    (d : (Fin 1 ⊕ Fin m)≃Site (1+k) (l+1))
    (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d)) (a : ℂ) :
    Measurable (fun p : U × SchurFlagSplitRows (schurFlagReindexedRingSupport d) q ↦
      crossoverRankOneRegressedMatrix d q a p.1 p.2) := by
  let S := schurFlagReindexedRingSupport d
  let Ω := U × SchurFlagSplitRows S q
  let Q : U→Matrix R (Fin 1) ℂ := schurFlagUnitaryColumns
  let A : Matrix (Fin 1) (Fin 1) ℂ := schurFlagUpperOfSpectral (fun _ ↦ a) 0
  let F (p : Ω) := ((Q p.1,A),p.2)
  have hQ : Measurable Q := (continuous_subtype_val.matrix_submatrix id Sum.inl).measurable
  have hF : Measurable F :=
    ((hQ.comp measurable_fst).prodMk (measurable_const (a:=A))).prodMk measurable_snd
  let G (p : (Matrix R (Fin 1) ℂ × Matrix (Fin 1) (Fin 1) ℂ) × SchurFlagSplitRows S q) :=
    schurFlagIntrinsicRegressionMap S q p.1 p.2
  have hG : Measurable G := measurable_schurFlagIntrinsicRegressionMap S q
  have hM := measurable_schurFlagSplitRowsMatrix S q
  change Measurable (schurFlagSplitRowsMatrix S q ∘ G ∘ F)
  exact hM.comp (hG.comp hF)

set_option maxHeartbeats 1400000 in
private theorem lintegral_crossoverRankOneRowRegression_weight
    (d : R≃I) (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d))
    (u : U) (z : Z) (g : Matrix R R ℂ→ℝ≥0∞) (hg : Measurable g)
    (hu : ∀ r, (schurFlagRowPivotBlock
      (schurFlagSupportedPivotEmbedding (schurFlagReindexedRingSupport d) q)
      (schurFlagUnitaryColumns u) r).det≠0) :
    let S := schurFlagReindexedRingSupport d
    let σ : ℝ≥0 := (6*(((1+k:ℕ):ℝ≥0)))⁻¹
    let p := (schurFlagUnitaryColumns u,schurFlagUpperOfSpectral z (0:P))
    let F (y : SchurFlagSplitRows S q) :=
      schurFlagUnitaryComplementDetWeight u z (schurFlagSplitRowsMatrix S q y)*
        g (schurFlagSplitRowsMatrix S q y)
    (∫⁻ y,F y ∂schurFlagRowRegression S q (σ:=σ) p.1 p.2)=
      ∫⁻ y,F (schurFlagIntrinsicRegressionMap S q p y) ∂schurFlagRegressionSampleLaw S q σ := by
  intro S σ p F
  let Y := SchurFlagSplitRows S q
  let X := schurFlagSplitRowsMatrix S q
  let C (y : Y) : (U × Z) × Matrix R R ℂ := ((u,z),X y)
  let F₀ (p : (U × Z) × Matrix R R ℂ) := schurFlagUnitaryComplementDetWeight p.1.1 p.1.2 p.2
  have hC : Measurable C := measurable_const.prodMk (measurable_schurFlagSplitRowsMatrix S q)
  have hF₀ : Measurable F₀ := measurable_schurFlagUnitaryComplementDetWeight
  have hF : Measurable F := (hF₀.comp hC).mul (hg.comp (measurable_schurFlagSplitRowsMatrix S q))
  let f := schurFlagIntrinsicRegressionMap S q p
  have hf : Measurable f := (measurable_schurFlagIntrinsicRegressionMap S q).comp
    (measurable_const.prodMk measurable_id)
  let ν := schurFlagRegressionSampleLaw S q σ
  have hLaw : schurFlagRowRegression S q (σ:=σ) p.1 p.2=ν.map f :=
    schurFlagRowRegression_eq_intrinsic S q σ p.1 p.2 hu
  change (∫⁻ y,F y ∂schurFlagRowRegression S q (σ:=σ) p.1 p.2)=∫⁻ y,F (f y) ∂ν
  rw [hLaw]
  exact lintegral_map (μ:=ν) hF hf

set_option maxHeartbeats 3600000 in
private theorem lintegral_crossoverRankOneHaarRegressedMatrixWeight
    (d : R≃I) (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d))
    (g : ℂ × M → ℝ≥0∞) (hg : Measurable g) :
    let S := schurFlagReindexedRingSupport d
    let σ : ℝ≥0 := (6*(((1+k:ℕ):ℝ≥0)))⁻¹
    let w (p : (Matrix R (Fin 1) ℂ × Z) × Matrix R R ℂ) :=
      g (p.1.2 0,p.2.submatrix d.symm d.symm)
    (∫⁻ u : U,(∫⁻ z : Z,∫⁻ v : P,schurFlagHaarRegressedMatrixWeight S q σ w u z v)
        ∂complexUnitaryHaar R) =
      ∫⁻ a : ℂ,∫⁻ u : U, crossoverRankOnePinConstraint d q a u *
        ∫⁻ y, ENNReal.ofReal (‖crossoverRankOnePinnedDet d q a a (u,y)‖^2)*
          g (a,(crossoverRankOneRegressedMatrix d q a u y).submatrix d.symm d.symm)
          ∂schurFlagRegressionSampleLaw S q σ
        ∂complexUnitaryHaar R := by
  intro S σ w
  let Y := SchurFlagSplitRows S q
  let ν := schurFlagRegressionSampleLaw S q σ
  let : SFinite ν := by unfold ν schurFlagRegressionSampleLaw; infer_instance
  let X (y : Y) := schurFlagSplitRowsMatrix S q y
  let P₀ (p : (U × ℂ) × Y) :=
    (((p.1.1,(fun _ : Fin 1 ↦ p.1.2)),crossoverRankOneRegressedMatrix d q p.1.2 p.1.1 p.2) :
      (U × Z) × Matrix R R ℂ)
  let F (p : (U × ℂ) × Y) :=
    schurFlagUnitaryComplementDetWeight (P₀ p).1.1 (P₀ p).1.2 (P₀ p).2 *
      g (p.1.2,(P₀ p).2.submatrix d.symm d.symm)
  let H (p : U × ℂ) := crossoverRankOnePinConstraint d q p.2 p.1*∫⁻ y,F (p,y) ∂ν
  have hA : Measurable (fun p : U × ℂ ↦ schurFlagUpperOfSpectral (fun _ : Fin 1 ↦ p.2) (0:P)) :=
    continuous_schurFlagUpperOfSpectral.measurable.comp
      ((Measurable.of_eval fun _ ↦ measurable_snd).prodMk measurable_const)
  have hQ : Measurable (schurFlagUnitaryColumns (k:=1) (m:=m)) :=
    (continuous_subtype_val.matrix_submatrix id Sum.inl).measurable
  have hK : Measurable (fun p : U × ℂ ↦ crossoverRankOnePinConstraint d q p.2 p.1) := by
    let C (p : Matrix R (Fin 1) ℂ × Matrix (Fin 1) (Fin 1) ℂ) :=
      schurFlagRowConstraintDensity S q σ p.1 p.2
    have hC : Measurable C := measurable_schurFlagRowConstraintDensity S q σ
    let j (p : U × ℂ) := (schurFlagUnitaryColumns p.1,schurFlagUpperOfSpectral (fun _ : Fin 1 ↦ p.2) (0:P))
    have hj : Measurable j := (hQ.comp measurable_fst).prodMk hA
    change Measurable (C ∘ j)
    exact hC.comp hj
  have hF : Measurable F := by
    have hP : Measurable P₀ :=
      (((measurable_fst.prodMk (Measurable.of_eval fun _ ↦ measurable_snd)).comp
        measurable_fst)).prodMk (measurable_crossoverRankOneRegressedMatrix d q)
    exact (measurable_schurFlagUnitaryComplementDetWeight.comp hP).mul
      (hg.comp ((measurable_snd.comp measurable_fst).prodMk
        ((continuous_id.matrix_submatrix _ _).measurable.comp (measurable_snd.comp hP))))
  have hH : Measurable H := hK.mul (hF.lintegral_prod_right' (ν:=ν))
  have hVan (z : Z) : ‖(Matrix.vandermonde z).det‖^2=1 := by simp [Matrix.vandermonde]
  let e := MeasurableEquiv.funUnique (Fin 1) ℂ
  let : IsEmpty (FlagLowerEntry 1) := ⟨fun p ↦ (ne_of_lt p.2.property) (Subsingleton.elim _ _)⟩
  have hVp : (volume : Measure P)=Measure.dirac 0 := Measure.volume_pi_eq_dirac 0
  have hInner : ∀ᵐ u ∂complexUnitaryHaar R,
      (∫⁻ z : Z,∫⁻ v : P,schurFlagHaarRegressedMatrixWeight S q σ w u z v)=
        ∫⁻ a : ℂ,H (u,a) := by
    filter_upwards [ae_haarFlag_rowPivots_ne_zero (schurFlagSupportedPivotEmbedding S q)] with u hu
    have hPoint (z : Z) :
        (∫⁻ v : P,schurFlagHaarRegressedMatrixWeight S q σ w u z v)=H (u,e z) := by
      rw [hVp,lintegral_dirac' 0 Subsingleton.measurable]
      unfold schurFlagHaarRegressedMatrixWeight
      rw [hVan,ENNReal.ofReal_one,one_mul]
      let Q := schurFlagUnitaryColumns u
      let A := schurFlagUpperOfSpectral z (0:P)
      let f := schurFlagIntrinsicRegressionMap S q (Q,A)
      let D (y : Y) := schurFlagUnitaryComplementDetWeight u z (X y) * w ((Q,z),X y)
      let g₀ (T : Matrix R R ℂ) := g (z 0,T.submatrix d.symm d.symm)
      have hg₀ : Measurable g₀ := hg.comp
        (measurable_const.prodMk (continuous_id.matrix_submatrix d.symm d.symm).measurable)
      have hLaw : (∫⁻ y,D y ∂schurFlagRowRegression S q (σ:=σ) Q A)=
          ∫⁻ y,D (f y) ∂ν := lintegral_crossoverRankOneRowRegression_weight d q u z g₀ hg₀ hu
      change schurFlagRowConstraintDensity S q σ Q A *
        (∫⁻ y,D y ∂schurFlagRowRegression S q (σ:=σ) Q A)=_
      rw [hLaw]
      have hz : (fun _ : Fin 1 ↦ e z)=z := e.symm_apply_apply z
      unfold H crossoverRankOnePinConstraint
      change schurFlagRowConstraintDensity S q σ Q A*(∫⁻ y,D (f y) ∂ν)=
        schurFlagRowConstraintDensity S q σ Q (schurFlagUpperOfSpectral (fun _ ↦ e z) 0) *
          ∫⁻ y,F ((u,e z),y) ∂ν
      rw [hz]
      congr 1
    simp_rw [hPoint]
    exact (volume_preserving_funUnique (Fin 1) ℂ).lintegral_comp
      (hH.comp (measurable_const.prodMk measurable_id))
  rw [lintegral_congr_ae hInner,lintegral_lintegral_swap hH.aemeasurable]
  apply lintegral_congr
  intro a
  apply lintegral_congr
  intro u
  unfold H
  congr 1
  apply lintegral_congr
  intro y
  simp only [F,P₀,crossoverRankOnePinnedDet,crossoverRankOnePinnedComplement,
    crossoverRankOneRegressedMatrix,schurFlagUnitaryComplementDetWeight,
    Fin.prod_univ_one,schurFlagComplementColumns_compress]

set_option maxHeartbeats 2100000 in
/-- The expected eigenvalue count retains the full band matrix in the
test, with the determinant-tilted rank-one regression on each fibre. -/
theorem lintegral_crossoverRankOneMatrixPalmCoarea
    (h : (l+1)*(1+k)=n+1) (hm : 1+m=n+1)
    (g : ℂ × M → ℝ≥0∞) (hg : Measurable g) :
    let d := schurFlagRingLayout h hm
    let S := schurFlagReindexedRingSupport d
    let q := schurFlagRingPivots d (by omega : 1≤1+k)
    let σ : ℝ≥0 := (6*(((1+k:ℕ):ℝ≥0)))⁻¹
    (∫⁻ A : M,∑ j : B,g (orderedEigenvalues A j,A) ∂matrixLaw (1+k) (l+1)) =
      ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+m) 1) *
        ∫⁻ a : ℂ,∫⁻ u : U,crossoverRankOnePinConstraint d q a u *
          ∫⁻ y,ENNReal.ofReal (‖crossoverRankOnePinnedDet d q a a (u,y)‖^2) *
            g (a,(crossoverRankOneRegressedMatrix d q a u y).submatrix d.symm d.symm)
            ∂schurFlagRegressionSampleLaw S q σ
          ∂complexUnitaryHaar R := by
  intro d S q σ
  have hW : 0<1+k := by omega
  have hk : 1≤1+k := by omega
  let H (A : M) := ∑ j : B,g (orderedEigenvalues A j,A)
  have hH : Measurable H := Finset.measurable_fun_sum _ fun j _ ↦ hg.comp
    ((measurable_orderedEigenvalues.eval (a:=j)).prodMk measurable_id)
  let Wt (p : (Matrix R (Fin 1) ℂ × Z) × Matrix R R ℂ) :=
    g (p.1.2 0,p.2.submatrix d.symm d.symm)
  have hWt : Measurable Wt := hg.comp
    (((measurable_pi_apply 0).comp (measurable_snd.comp measurable_fst)).prodMk
      ((continuous_id.matrix_submatrix _ _).measurable.comp measurable_snd))
  let G (p : E × Matrix R R ℂ) := Wt ((schurFlagLocalFrame p.1,schurFlagChartEigenvalues p.1),p.2)
  have hG : Measurable G := hWt.comp
    (((continuous_schurFlagLocalFrame.measurable.prodMk measurable_schurFlagChartEigenvalues).comp
      measurable_fst).prodMk measurable_snd)
  have hMatch : ∀ᵐ A ∂matrixLaw (1+k) (l+1),
      (∑' x : SchurFlagInvariantPoints (A.submatrix d d),G (x.val,A.submatrix d d))=H A := by
    filter_upwards [sum_ringSchurFlags_ae h hm hW hk] with A hA
    have hUndo : (A.submatrix d d).submatrix d.symm d.symm=A := by
      rw [Matrix.submatrix_submatrix]
      simp
    simp only [G,Wt,hUndo]
    rw [hA.2.2 (fun z ↦ g (z 0,A))]
    let e : (Fin 1 ↪ B) ≃ B :=
      { toFun := fun f ↦ f 0
        invFun := fun j ↦ ⟨fun _ ↦ j,fun _ _ _ ↦ Subsingleton.elim _ _⟩
        left_inv := fun f ↦ Function.Embedding.ext fun i ↦ by
          rw [show i=0 from Subsingleton.elim _ _]
          rfl
        right_inv := fun _ ↦ rfl }
    exact e.sum_comp (fun j ↦ g (orderedEigenvalues A j,A))
  have hAffine := lintegral_bandMatrix_eq_affineSchur_of_matrixFibreWeight h hm hW hk H hH G hG hMatch
  have hRank := lintegral_affineSchur_matrixFibreWeight_eq_rankSet h hm hW hk G hG
  have hReg := lintegral_affineSchurRank_eq_matrixRegression h hm hW hk G hG
  have hHaar := lintegral_affineSchurMatrixRegression_eq_haar_of_invariant S q hW Wt hWt
    (fun _ _ _ _ _ _ ↦ rfl)
  exact (((hAffine.trans hRank).trans hReg).trans hHaar).trans
    (congrArg (ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+m) 1) * ·)
      (lintegral_crossoverRankOneHaarRegressedMatrixWeight d q g hg))

end NHBandPoisson
