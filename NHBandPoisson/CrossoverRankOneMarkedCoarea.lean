module

public import NHBandPoisson.CrossoverRankOneSchurBlockMark
public import NHBandPoisson.SchurFlagHaarIntensityDensity
public import NHBandPoisson.SchurFlagHaarBlockRank

/-! Schur coarea with the block masses of the actual right eigenline
retained in the spectral test. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal

namespace NHBandPoisson

variable {l k m n : ℕ}
local notation "J" => Fin (l+1)
local notation "R" => Fin 1 ⊕ Fin m
local notation "E" => SchurFlagChartCoordinates 1 m
local notation "I" => Site (1+k) (l+1)
local notation "M" => BandMatrix (1+k) (l+1)
local notation "B" => BandEigenvalueIndex (1+k) (l+1)
local notation "V" => Matrix R (Fin 1) ℂ
local notation "Z" => Fin 1 → ℂ
local notation "P" => FlagLowerEntry 1 → ℂ

private def markedSchurCount (g : ℂ × (J → ℝ) → ℝ≥0∞) (A : M) :=
  ∑ j : B,g (orderedEigenvalues A j,markedBlockMass (orderedRightLine A j))

private theorem measurable_markedSchurCount {g : ℂ × (J → ℝ) → ℝ≥0∞}
    (hg : Measurable g) : Measurable (markedSchurCount (k:=k) g) := by
  unfold markedSchurCount
  apply Finset.measurable_fun_sum
  intro j _
  have hM : Measurable (fun A : M ↦ markedBlockMass (orderedRightLine A j)) :=
    measurable_pi_iff.mpr fun i ↦
      (continuous_markedBlockMass i).measurable.comp (measurable_orderedRightLine j)
  exact hg.comp ((measurable_orderedEigenvalues.eval (a:=j)).prodMk hM)

private theorem tsum_crossoverRankOneSchurChartBlockMark_eq_ordered
    (d : R ≃ I) (A : M) (hA : A.charpoly.Separable)
    (hCount : ∀ f : Z → ℝ≥0∞,
      (∑' x : SchurFlagInvariantPoints (A.submatrix d d), f (schurFlagChartEigenvalues x.val)) =
        ∑ e : Fin 1 ↪ B, f (orderedEigenvalues A ∘ e))
    (g : ℂ × (J → ℝ) → ℝ≥0∞) :
    (∑' x : SchurFlagInvariantPoints (A.submatrix d d),
      g (schurFlagChartEigenvalues x.val 0,crossoverRankOneSchurColumnMark d (schurFlagLocalFrame x.val))) =
      markedSchurCount g A := by
  classical
  let M₀ (a : ℂ) := ∃ j : B, orderedEigenvalues A j=a
  let F (a : ℂ) := if h : M₀ a then g (a,markedBlockMass (orderedRightLine A h.choose)) else 0
  have hf (a : ℂ) (j : B) (hj : orderedEigenvalues A j=a) :
      F a=g (a,markedBlockMass (orderedRightLine A j)) := by
    have h : M₀ a := ⟨j,hj⟩
    have hEq : h.choose=j := (orderedEigenvalues_injective_of_separable hA) (h.choose_spec.trans hj.symm)
    unfold F
    rw [dite_eq_left h,hEq]
  have hY : (A.submatrix d d).charpoly=A.charpoly := Matrix.charpoly_reindex d.symm A
  have hG (x : SchurFlagInvariantPoints (A.submatrix d d)) :
      g (schurFlagChartEigenvalues x.val 0,crossoverRankOneSchurColumnMark d (schurFlagLocalFrame x.val)) =
        F (schurFlagChartEigenvalues x.val 0) := by
    have hR := (schurFlagChartEigenvalues_simple _ (hY.symm ▸ hA) x).2 0
    rw [hY] at hR
    have hm := (Polynomial.mem_roots A.charpoly_monic.ne_zero).mpr hR
    rw [← orderedEigenvalues_multiset] at hm
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp hm)
    rw [hf _ j hj,crossoverRankOneSchurColumnMark_eq_rightEigenline d A hA j x hj.symm]
  let e : (Fin 1 ↪ B) ≃ B :=
    { toFun := fun f ↦ f 0
      invFun := fun j ↦ ⟨fun _ ↦ j,fun _ _ _ ↦ Subsingleton.elim _ _⟩
      left_inv := fun f ↦ Function.Embedding.ext fun i ↦ by
        rw [show i=0 from Subsingleton.elim _ _]
        rfl
      right_inv := fun _ ↦ rfl }
  simp_rw [hG]
  rw [hCount (fun z ↦ F (z 0))]
  change (∑ f : Fin 1 ↪ B, F (orderedEigenvalues A (e f)))=_
  calc
    _ = ∑ j : B,F (orderedEigenvalues A j) := e.sum_comp (fun j ↦ F (orderedEigenvalues A j))
    _ = _ := Finset.sum_congr rfl (fun j _ ↦ hf _ j rfl)

set_option maxHeartbeats 1800000 in
/-- The joint expected eigenvalue and right eigenline mass count has
its rank-one Haar regression coarea formula. -/
theorem lintegral_crossoverRankOneMarkedCoarea
    (h : (l+1)*(1+k)=n+1) (hm : 1+m=n+1)
    (g : ℂ × (J → ℝ) → ℝ≥0∞) (hg : Measurable g) :
    let d := schurFlagRingLayout h hm
    let S := schurFlagReindexedRingSupport d
    let q := schurFlagRingPivots d (by omega : 1≤1+k)
    let σ : ℝ≥0 := (6*(((1+k:ℕ):ℝ≥0)))⁻¹
    (∫⁻ A : M, ∑ j : B, g (orderedEigenvalues A j,markedBlockMass (orderedRightLine A j))
        ∂matrixLaw (1+k) (l+1)) =
      ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+m) 1) *
        ∫⁻ a : ℂ, ∫⁻ u : ComplexUnitary R,
          schurFlagHaarDividedWeight S q σ u (fun _ ↦ a) (0:P) *
            g (a,crossoverRankOneSchurBlockMass d u) ∂complexUnitaryHaar R := by
  intro d S q σ
  have hW : 0<1+k := by omega
  have hk : 1≤1+k := by omega
  let H : M → ℝ≥0∞ := markedSchurCount g
  let Wt (p : V × Z) := g (p.2 0,crossoverRankOneSchurColumnMark d p.1)
  let G (x : E) := Wt (schurFlagLocalFrame x,schurFlagChartEigenvalues x)
  have hWt : Measurable Wt := hg.comp (((measurable_pi_apply 0).comp measurable_snd).prodMk
    ((measurable_crossoverRankOneSchurColumnMark d).comp measurable_fst))
  have hG : Measurable G := hWt.comp
    (continuous_schurFlagLocalFrame.measurable.prodMk measurable_schurFlagChartEigenvalues)
  have hMatch : ∀ᵐ A ∂matrixLaw (1+k) (l+1),
      (∑' x : SchurFlagInvariantPoints (A.submatrix d d),G x.val)=H A := by
    filter_upwards [sum_ringSchurFlags_ae h hm hW hk,ae_charpoly_separable (ℓ:=l+1) hW] with A hC hA
    exact tsum_crossoverRankOneSchurChartBlockMark_eq_ordered d A hA hC.2.2 g
  have hAffine := lintegral_bandMatrix_eq_affineSchur_of_fibreWeight h hm hW hk H
    (measurable_markedSchurCount hg) G hG hMatch
  have hRank := lintegral_affineSchur_eq_rankSet h hm hW hk G hG
  have hReg := lintegral_affineSchurRank_eq_regression h hm hW hk G hG
  have hHaar := lintegral_affineSchurRegression_eq_haar_of_invariant S q hW Wt hWt
    (fun X T _ hT z ↦ by unfold Wt; rw [crossoverRankOneSchurColumnMark_mul d X T hT])
  change (∫⁻ A, H A ∂matrixLaw (1+k) (l+1))=_
  refine ((hAffine.trans hRank).trans hReg).trans (hHaar.trans ?_)
  let c := ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+m) 1)
  apply congrArg (c * ·)
  let e := MeasurableEquiv.funUnique (Fin 1) ℂ
  let : IsEmpty (FlagLowerEntry 1) :=
    ⟨fun p ↦ (ne_of_lt p.2.property) (Subsingleton.elim _ _)⟩
  have hVp : (volume : Measure P)=Measure.dirac 0 := Measure.volume_pi_eq_dirac 0
  let F (p : ComplexUnitary R × ℂ) :=
    schurFlagHaarDividedWeight S q σ p.1 (fun _ ↦ p.2) (0:P) *
      g (p.2,crossoverRankOneSchurBlockMass d p.1)
  have hF : Measurable F := by
    have hz : Measurable (fun p : ComplexUnitary R × ℂ ↦ (fun _ : Fin 1 ↦ p.2)) :=
      measurable_pi_iff.mpr fun _ ↦ measurable_snd
    have hWt₀ := (measurable_schurFlagHaarDividedWeight S q σ).comp
      ((measurable_fst.prodMk hz).prodMk (measurable_const (a:=(0:P))))
    exact hWt₀.mul (hg.comp (measurable_snd.prodMk
      ((measurable_crossoverRankOneSchurBlockMass d).comp measurable_fst)))
  have hInner : ∀ᵐ u ∂complexUnitaryHaar R,
      (∫⁻ z : Z, ∫⁻ v : P,
        schurFlagHaarRegressedWeight S q σ u z v * Wt (schurFlagUnitaryColumns u,z)) =
      ∫⁻ a : ℂ, F (u,a) := by
    filter_upwards [ae_haarFlag_rowPivots_ne_zero (schurFlagSupportedPivotEmbedding S q)] with u hu
    have hPoint (z : Z) :
        (∫⁻ v : P, schurFlagHaarRegressedWeight S q σ u z v * Wt (schurFlagUnitaryColumns u,z))=
        F (u,e z) := by
      rw [hVp,lintegral_dirac' 0 Subsingleton.measurable]
      unfold F Wt schurFlagHaarRegressedWeight schurFlagHaarDividedWeight
      rw [schurFlagHaarDetMoment_eq_regression S q σ u (fun _ ↦ e z) (0:P) hu,
        crossoverRankOneSchurColumnMark_unitary]
      have hz : (fun _ : Fin 1 ↦ e z)=z := e.symm_apply_apply z
      rw [hz,show e z=z 0 from rfl]
      have hV : ‖(Matrix.vandermonde z).det‖^2=1 := by simp [Matrix.vandermonde]
      rw [hV,ENNReal.ofReal_one,one_mul]
    simp_rw [hPoint]
    exact (volume_preserving_funUnique (Fin 1) ℂ).lintegral_comp
      (hF.comp (measurable_const.prodMk measurable_id))
  rw [lintegral_congr_ae hInner]
  exact lintegral_lintegral_swap hF.aemeasurable

theorem ae_crossoverRankOneMarkedBlockMass_pos
    (h : (l+1)*(1+k)=n+1) (hm : 1+m=n+1) :
    ∀ᵐ A ∂matrixLaw (1+k) (l+1), ∀ (j : B) (i : J),
      0<markedBlockMass (orderedRightLine A j) i := by
  let d := schurFlagRingLayout h hm
  let q := schurFlagRingPivots d (by omega : 1≤1+k)
  let s := {p : ℂ × (J → ℝ) | ∀ i, 0<p.2 i}
  have hs : MeasurableSet s := by
    unfold s
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_Ioi.preimage ((measurable_pi_apply i).comp measurable_snd)
  let g : ℂ × (J → ℝ) → ℝ≥0∞ := sᶜ.indicator 1
  have hg : Measurable g := measurable_const.indicator hs.compl
  let H : M → ℝ≥0∞ := markedSchurCount g
  have hH : Measurable H := measurable_markedSchurCount hg
  have hCoarea := lintegral_crossoverRankOneMarkedCoarea h hm g hg
  let S := schurFlagReindexedRingSupport d
  let σ : ℝ≥0 := (6*(((1+k:ℕ):ℝ≥0)))⁻¹
  have hI (a : ℂ) :
      (∫⁻ u, schurFlagHaarDividedWeight S q σ u (fun _ ↦ a) (0:P) *
        g (a,crossoverRankOneSchurBlockMass d u) ∂complexUnitaryHaar R)=0 := by
    rw [← lintegral_zero]
    apply lintegral_congr_ae
    filter_upwards [ae_schurFlagRingBlockMass_posDef d (by omega) (by omega)] with u hu
    have hMem : (a,crossoverRankOneSchurBlockMass d u)∈s :=
      crossoverRankOneSchurBlockMass_pos d u hu
    simp only [g,indicator_of_notMem (show (a,crossoverRankOneSchurBlockMass d u)∉sᶜ from
      notMem_compl_iff.mpr hMem),mul_zero]
  have hZ : (∫⁻ A, H A ∂matrixLaw (1+k) (l+1))=0 := by
    refine hCoarea.trans ?_
    have hZero := (lintegral_congr hI).trans (lintegral_zero : (∫⁻ _ : ℂ, (0:ℝ≥0∞))=0)
    change ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+m) 1) *
        (∫⁻ a : ℂ, ∫⁻ u, schurFlagHaarDividedWeight S q σ u (fun _ ↦ a) (0:P) *
          g (a,crossoverRankOneSchurBlockMass d u) ∂complexUnitaryHaar R)=0
    rw [hZero,mul_zero]
  filter_upwards [(lintegral_eq_zero_iff hH).mp hZ] with A hA
  intro j
  have hj : g (orderedEigenvalues A j,markedBlockMass (orderedRightLine A j))=0 := by
    apply le_antisymm _ zero_le
    exact (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ j)).trans_eq hA
  by_contra h
  have hp : (orderedEigenvalues A j,markedBlockMass (orderedRightLine A j))∈sᶜ := h
  simp [g,indicator_of_mem hp] at hj

end NHBandPoisson
