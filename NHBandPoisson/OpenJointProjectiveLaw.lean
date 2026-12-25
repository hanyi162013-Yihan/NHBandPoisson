module

public import NHBandPoisson.JointProjectiveMeasure

/-! Joint tests of the two normalized eigenlines and the spectral
location under the ordinary open Gaussian matrix law. -/

@[expose] public section

open MeasureTheory
open scoped Matrix BigOperators ComplexConjugate ENNReal NNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

noncomputable def jointChartUnitLineTest {n : ℕ} (S : Fin (n+1) → Fin (n+1) → Prop)
    [DecidableRel S] (hS : ∀ i j,JointScalarPivot i j → S i j)
    (H : ℂ × JointLinePair n → ℝ≥0∞) (x : JointSupportedEntry S → ℂ) : ℝ≥0∞ :=
  let p := jointChartParametersOfEntry S hS x
  H (p.2.2.1,normalizedGaussianDirection (jointChartLine p.1),normalizedGaussianDirection (jointChartLine p.2.1))

theorem measurable_jointChartUnitLineTest {n : ℕ} (S : Fin (n+1) → Fin (n+1) → Prop)
    [DecidableRel S] (hS : ∀ i j,JointScalarPivot i j → S i j)
    {H : ℂ × JointLinePair n → ℝ≥0∞} (hH : Measurable H) :
    Measurable (jointChartUnitLineTest S hS H) := by
  let p := jointChartEntryEquiv S hS
  let c := measurable_normalizedGaussianDirection.comp (measurable_jointChartLine (n:=n))
  exact hH.comp ((measurable_snd.snd.fst.prodMk ((c.comp measurable_fst).prodMk
    (c.comp measurable_snd.fst))).comp p.toContinuousLinearEquiv.continuous.measurable)

def jointOffPinPairNonzero {n : ℕ} : Set ((Fin n → ℂ) × (Fin n → ℂ)) :=
  {p | (∀ j,p.1 j≠0) ∧ (∀ j,p.2 j≠0)}

theorem measurableSet_jointOffPinPairNonzero {n : ℕ} :
    MeasurableSet (jointOffPinPairNonzero (n:=n)) := by
  have h : jointOffPinPairNonzero (n:=n) =
      (⋂ j : Fin n,{p | p.1 j≠0}) ∩ (⋂ j : Fin n,{p | p.2 j≠0}) := by ext p; simp [jointOffPinPairNonzero]
  rw [h]
  exact (MeasurableSet.iInter fun j ↦ (measurableSet_eq_fun ((measurable_pi_apply j).comp measurable_fst)
    measurable_const).compl).inter (MeasurableSet.iInter fun j ↦ (measurableSet_eq_fun
      ((measurable_pi_apply j).comp measurable_snd) measurable_const).compl)

set_option maxHeartbeats 3500000 in
theorem lintegral_openJointGaussian_chartLineTest (hW : 0<W) (hℓ : 0<ℓ)
    (H : ℂ × JointLinePair (OpenJointScalarCount W ℓ) → ℝ≥0∞) (hH : Measurable H) :
    let n := OpenJointScalarCount W ℓ
    let S := openJointScalarSupport hW hℓ
    let hS := openJointScalarSupport_pivots hW hℓ
    (∑ j : JointSpectralLabel n, ∫⁻ x,
      jointChartUnitLineTest S hS H (jointSquareBranchInverse S j (openJointScalarEntries hW hℓ x)) ∂openSampleLaw W ℓ)=
      jointGaussianFibreConstant W S * ∫⁻ z,
        ∫⁻ p : (Fin n → ℂ) × (Fin n → ℂ), jointProjectiveVolumeWeight p.1*jointProjectiveVolumeWeight p.2*
          (jointOffPinPairNonzero.indicator (fun q ↦
            let L := normalizedGaussianDirection (jointChartLine q.1)
            let R := normalizedGaussianDirection (jointChartLine q.2)
            jointSpectralFibreWeight W S hS z L R*H (z,L,R))) p := by
  intro n S hS
  let e := jointSeparatedCoordinatesEquiv S hS
  let C := jointSquareEigenpairChart S hS
  let D := jointSquareChartNonzeroDomain S hS
  let V := JointSupportedEntry S → ℂ
  let A := Fin n → ℂ
  let B := JointOffPivotEntry S → ℂ
  let X := JointSeparatedCoordinates S
  let d := jointOffPinPairNonzero (n:=n)
  let L (p : A) := normalizedGaussianDirection (jointChartLine p)
  have hL : Measurable L := measurable_normalizedGaussianDirection.comp measurable_jointChartLine
  let J (x : V) := ENNReal.ofReal |(fderiv ℝ C x).det|
  have hJ : Measurable J := ENNReal.measurable_ofReal.comp
    ((continuous_abs.measurable.comp ContinuousLinearMap.continuous_det.measurable).comp (measurable_fderiv ℝ C))
  let Q (q : X) := (q.1.2,q.2.1)
  have hQ : Measurable Q := measurable_fst.snd.prodMk measurable_snd.fst
  let G (q : X) := jointConstraintGraphMatrix S hS (jointChartLine q.1.2) (jointChartLine q.2.1)
  have hG : Measurable G := by
    let f (q : X) : JointLinePair n := (jointChartLine q.1.2,jointChartLine q.2.1)
    have h₁ : Measurable (fun q : X ↦ q.1.2) := measurable_fst.snd
    have h₂ : Measurable (fun q : X ↦ q.2.1) := measurable_snd.fst
    have hf : Measurable f := (measurable_jointChartLine.comp h₁).prodMk (measurable_jointChartLine.comp h₂)
    change Measurable ((fun p : JointLinePair n ↦ jointConstraintGraphMatrix S hS p.1 p.2) ∘ f)
    exact (measurable_jointConstraintGraphMatrix S hS).comp hf
  let a (q : X) := jointSpectralDiagonalEntries S q.1.1
  have ha : Measurable a := measurable_pi_iff.mpr (fun i ↦ by
    by_cases h : i.val.1=i.val.2
    · simpa only [a,jointSpectralDiagonalEntries,ite_eq_left h] using (measurable_fst.fst : Measurable (fun q : X ↦ q.1.1))
    · simpa only [a,jointSpectralDiagonalEntries,ite_eq_right h] using (measurable_const (a:=(0:ℂ))))
  let M (q : X) := G q*ᵥq.2.2+a q
  have hM : Measurable M := by
    apply measurable_pi_iff.mpr
    intro i
    simp only [M,Pi.add_apply,Matrix.mulVec_apply,dotProduct,Matrix.row]
    exact (Finset.measurable_sum _ (fun j _ ↦ hG.eval_matrix.mul ((measurable_pi_apply j).comp measurable_snd.snd))).add
      ((measurable_pi_apply i).comp ha)
  let K (q : X) := H (q.1.1,L q.1.2,L q.2.1)
  have hK : Measurable K := by
    let f (q : X) : ℂ × JointLinePair n := (q.1.1,L q.1.2,L q.2.1)
    have hf : Measurable f := measurable_fst.fst.prodMk
      ((hL.comp measurable_fst.snd).prodMk (hL.comp measurable_snd.fst))
    change Measurable (H ∘ f)
    exact hH.comp hf
  let F (q : X) := (Q ⁻¹' d).indicator (fun p ↦ J (e.symm p)*(jointGaussianEntriesDensity W S (M p)*K p)) q
  have hF : Measurable F := ((hJ.comp e.symm.measurable).mul
    (((measurable_jointGaussianEntriesDensity W S).comp hM).mul hK)).indicator
      (hQ measurableSet_jointOffPinPairNonzero)
  have hLaw := lintegral_openJointGaussianUnlabelled hW hℓ (fun p ↦ jointChartUnitLineTest S hS H p.2)
    ((measurable_jointChartUnitLineTest S hS hH).comp measurable_snd)
  rw [hLaw,← lintegral_indicator (isOpen_jointSquareChartNonzeroDomain S hS).measurableSet]
  have hTerm (x : V) : D.indicator
      (fun v ↦ J v*(jointGaussianEntriesDensity W S (C v)*jointChartUnitLineTest S hS H v)) x=F (e x) := by
    let q := e x
    have hp := jointChartParametersOfEntry_separated S hS q
    rw [show e.symm q=x from e.symm_apply_apply x] at hp
    have hD : x∈D ↔ Q q∈d := by
      change jointChartParametersOfEntry S hS x∈jointSupportedNonzeroDomain S ↔_
      rw [hp]
      rfl
    by_cases hx : x∈D
    · have hq := hD.mp hx
      rw [Set.indicator_of_mem hx]
      unfold F
      have hq' : e x∈Q ⁻¹' d := hq
      rw [Set.indicator_of_mem hq']
      have hC : C (e.symm q)=M q :=
        jointSquareEigenpairChart_eq_kernel_plus_diagonal S hS q.1.1 q.1.2 q.2.1 hq.1 hq.2 q.2.2
      rw [show e.symm q=x from e.symm_apply_apply x] at hC
      rw [hC]
      unfold jointChartUnitLineTest K
      rw [hp]
      simp only [q,e,MeasurableEquiv.symm_apply_apply]
      rfl
    · have hq : e x∉Q ⁻¹' d := fun h ↦ hx (hD.mpr h)
      rw [Set.indicator_of_notMem hx]
      exact (Set.indicator_of_notMem hq _).symm
  rw [lintegral_congr hTerm,(measurePreserving_jointSeparatedCoordinatesEquiv S hS).lintegral_comp hF]
  let U (z : ℂ) (l : A) (r : A) :=
    d.indicator (fun q ↦ jointSpectralFibreWeight W S hS z (L q.1) (L q.2)*H (z,L q.1,L q.2)) (l,r)
  have hU : Measurable (fun q : ℂ × (A × A) ↦ U q.1 q.2.1 q.2.2) := by
    let k (q : ℂ × (A × A)) : ℂ × JointLinePair n := (q.1,L q.2.1,L q.2.2)
    have hk : Measurable k := measurable_fst.prodMk ((hL.comp measurable_snd.fst).prodMk (hL.comp measurable_snd.snd))
    let f (q : ℂ × (A × A)) := jointSpectralFibreWeight W S hS q.1 (L q.2.1) (L q.2.2) * H (k q)
    have hf : Measurable f := (((measurable_jointSpectralFibreWeight W S hS).comp hk).mul (hH.comp hk))
    have hd : MeasurableSet (Prod.snd ⁻¹' d : Set (ℂ × (A × A))) :=
      measurable_snd measurableSet_jointOffPinPairNonzero
    convert hf.indicator hd using 1
    funext q
    by_cases h : q.2∈d <;> simp [U,f,k,h]
  have hSlice (z : ℂ) (l r : A) :
      (∫⁻ b : B,F ((z,l),(r,b)))=jointGaussianFibreConstant W S*
        (jointProjectiveVolumeWeight l*jointProjectiveVolumeWeight r*U z l r) := by
    by_cases h : (l,r)∈d
    · have h₂ (b : B) : ((z,l),(r,b))∈Q ⁻¹' d := h
      have h₃ (b : B) : C (e.symm ((z,l),(r,b)))=M ((z,l),(r,b)) :=
        jointSquareEigenpairChart_eq_kernel_plus_diagonal S hS z l r h.1 h.2 b
      have h₄ (b : B) : F ((z,l),(r,b))=J (e.symm ((z,l),(r,b)))*
          (jointGaussianEntriesDensity W S (C (e.symm ((z,l),(r,b))))*H (z,L l,L r)) := by
        unfold F K
        rw [Set.indicator_of_mem (h₂ b),h₃]
      rw [lintegral_congr h₄,lintegral_jointAffineGaussianFibre_lineTest W hW S hS z l r h.1 h.2]
      unfold U
      rw [Set.indicator_of_mem h]
      exact mul_assoc _ _ _
    · have h₂ (b : B) : F ((z,l),(r,b))=0 := by
        have h' : ((z,l),(r,b))∉Q ⁻¹' d := h
        exact Set.indicator_of_notMem h' _
      simp_rw [h₂]
      rw [lintegral_zero]
      unfold U
      rw [Set.indicator_of_notMem h,mul_zero,mul_zero]
  let G' (q : ℂ × (A × A)) := jointProjectiveVolumeWeight q.2.1*jointProjectiveVolumeWeight q.2.2*
    U q.1 q.2.1 q.2.2
  have hDens : Measurable (jointProjectiveVolumeWeight (n:=n)) := measurable_jointProjectiveVolumeWeight
  have hG' : Measurable G' := ((hDens.comp measurable_snd.fst).mul (hDens.comp measurable_snd.snd)).mul hU
  change (∫⁻ p : (ℂ × A) × (A × B),F p ∂(volume : Measure (ℂ × A)).prod (volume : Measure (A × B)))=_
  rw [lintegral_prod _ hF.aemeasurable]
  have hr (p : ℂ × A) : (∫⁻ q : A × B,F (p,q))=∫⁻ r : A,∫⁻ b : B,F (p,(r,b)) := by
    have hm : Measurable (fun q : A × B ↦ F (p,q)) :=
      hF.comp (measurable_const.prodMk measurable_id)
    exact lintegral_prod _ hm.aemeasurable
  have hFubini (p : ℂ × A) :
      (∫⁻ q : A × B,F (p,q))=∫⁻ r : A,jointGaussianFibreConstant W S*G' (p.1,p.2,r) :=
    (hr p).trans (lintegral_congr (fun r ↦ hSlice p.1 p.2 r))
  have hRewrite : (∫⁻ p : ℂ × A,∫⁻ q : A × B,F (p,q))=
      ∫⁻ p : ℂ × A,∫⁻ r : A,jointGaussianFibreConstant W S*G' (p.1,p.2,r) :=
    lintegral_congr hFubini
  rw [hRewrite]
  have hp : Measurable (fun p : ℂ × A ↦ ∫⁻ r : A,jointGaussianFibreConstant W S * G' (p.1,p.2,r)) := by
    let f (q : (ℂ × A) × A) := (q.1.1,q.1.2,q.2)
    have hf : Measurable f := measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
    exact ((hG'.comp hf).const_mul _).lintegral_prod_right'
  change (∫⁻ p : ℂ × A, (∫⁻ r : A,jointGaussianFibreConstant W S*G' (p.1,p.2,r)))=_
  change (∫⁻ p : ℂ × A,(∫⁻ r : A,jointGaussianFibreConstant W S*G' (p.1,p.2,r))
      ∂(volume : Measure ℂ).prod (volume : Measure A))=_
  rw [lintegral_prod _ hp.aemeasurable]
  have hz (z : ℂ) : Measurable (fun q : A × A ↦ G' (z,q)) :=
    hG'.comp (measurable_const.prodMk measurable_id)
  have hZ (z : ℂ) : (∫⁻ l : A,∫⁻ r : A,jointGaussianFibreConstant W S * G' (z,l,r))=
      jointGaussianFibreConstant W S*(∫⁻ p : A × A,G' (z,p)) := by
    rw [← lintegral_prod _ ((hz z).const_mul _).aemeasurable,lintegral_const_mul _ (hz z)]
    rfl
  simp_rw [hZ]
  exact lintegral_const_mul _ hG'.lintegral_prod_right'

end NHBandPoisson
