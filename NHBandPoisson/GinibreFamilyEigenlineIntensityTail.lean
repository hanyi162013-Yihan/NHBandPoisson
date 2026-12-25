module

public import NHBandPoisson.GinibreHaarFamilyQuadraticTail
public import NHBandPoisson.GinibreEigenlineHermitianObservable
public import NHBandPoisson.DelocalizedConditionedMassRange

/-! The finite-family Chernoff bound transfers to the original right
eigenline intensity, with an explicit cost for nonflat block masses. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

def ginibreMarkedHermitianFamilyFailure {W L : ℕ} {J : Type*}
    (A : J→BandMatrix W L) (x : ℝ) : Set (BandMatrix W L) :=
  {P | ∃ j,x < |ginibreEigenlineHermitianForm (A j) P-(A j).trace.re/((W*L:ℕ):ℝ)| }

theorem measurableSet_ginibreMarkedHermitianFamilyFailure {W L : ℕ} {J : Type*} [Finite J]
    (A : J→BandMatrix W L) (x : ℝ) : MeasurableSet (ginibreMarkedHermitianFamilyFailure A x) := by
  unfold ginibreMarkedHermitianFamilyFailure
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun j ↦ measurableSet_lt measurable_const
    (continuous_abs.measurable.comp ((continuous_ginibreEigenlineHermitianForm (A j)).measurable.sub_const _))

set_option maxHeartbeats 9500000 in
theorem measure_ginibreRightIntensityHermitianFamilyFailure_le {J : Type*} [Fintype J]
    (L k : ℕ) (hL : 4≤L)
    (A : J→BandMatrix (k+1) L) (hA : ∀ j,(A j).IsHermitian) (hC : ∀ j,‖A j‖≤1)
    (B : Set ℂ) (hB : MeasurableSet B)
    {ε t z : ℝ} (hε : 0≤ε) (ht : 0≤t) (hz : 0≤z) (hSmall : ε+t≤1) :
    let W := k+1
    let N := (W:ℝ)*L
    let μ := rightEigenpairIntensity W L
    μ (B×ˢginibreMarkedHermitianFamilyFailure A (z+3*(ε+t)))≤
      μ (Prod.fst ⁻¹' B ∩ markedBlockFlatnessFailure ε W L)+
      ((L:ℝ≥0∞)*(2*ENNReal.ofReal (Real.exp (-(W:ℝ)*min (t^2) t/8)))+
        (Fintype.card J:ℝ≥0∞)*(2*ENNReal.ofReal (Real.exp (-N*min (z^2) z/8)))) := by
  intro W N μ
  let T := EigenpairMark W L
  let U := Fin L→Fin W→ℂ
  let κ := Measure.pi (fun _ : Fin L ↦ kernelSphereLaw (Fin W))
  let F (p : T×U) := ginibreEigenlineFromBlockDirections (spectralAndBlockMasses p.1,p.2)
  let E := B×ˢginibreMarkedHermitianFamilyFailure A (z+3*(ε+t))
  let D := Prod.fst ⁻¹' B ∩ markedBlockFlatnessFailure ε W L
  let K := (L:ℝ≥0∞)*(2*ENNReal.ofReal (Real.exp (-(W:ℝ)*min (t^2) t/8)))+
    (Fintype.card J:ℝ≥0∞)*(2*ENNReal.ofReal (Real.exp (-N*min (z^2) z/8)))
  have hW : 0<W := Nat.succ_pos _
  have hL' : 0<L := by omega
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_rightEigenpairIntensity hW hL'
  have hE : MeasurableSet E := hB.prod (measurableSet_ginibreMarkedHermitianFamilyFailure _ _)
  have hD : MeasurableSet D := (measurable_fst hB).inter (measurableSet_markedBlockFlatnessFailure ε)
  have hF : Measurable F := measurable_ginibreEigenlineFromBlockDirections.comp
    ((measurable_spectralAndBlockMasses.comp measurable_fst).prodMk measurable_snd)
  have hLaw : (μ.prod κ).map F=μ := by
    let G : T×U→(ℂ×(Fin L→ℝ))×U := Prod.map spectralAndBlockMasses id
    have hG : Measurable G := measurable_spectralAndBlockMasses.prodMap measurable_id
    change (μ.prod κ).map (ginibreEigenlineFromBlockDirections∘G)=μ
    rw [← Measure.map_map measurable_ginibreEigenlineFromBlockDirections hG]
    have hMap : (μ.prod κ).map G=(μ.map spectralAndBlockMasses).prod κ := by
      unfold G
      rw [← Measure.map_prod_map _ _ measurable_spectralAndBlockMasses measurable_id,Measure.map_id]
    rw [hMap]
    exact map_prod_ginibreEigenlineFromBlockDirections_eq_rightIntensity hW hL
  have hTerm : ∀ᵐ p ∂μ,κ ((fun u ↦ (p,u)) ⁻¹' (F ⁻¹' E))≤D.indicator 1 p+K := by
    filter_upwards [ae_rightEigenpairIntensity_positiveBlockProjector hW hL] with p hp
    obtain ⟨v,hv,he⟩ := hp.1
    let m := markedBlockMass p.2
    have hm (i : Fin L) : 0≤m i := (hp.2 i).le
    have hm₁ : ∑ i,m i=1 := by
      unfold m
      simp only [← he,markedBlockMass_lineProjector]
      exact hv
    by_cases hBulk : p.1∈B
    · by_cases hBad : p∈markedBlockFlatnessFailure ε W L
      · have h' : p∈D := ⟨hBulk,hBad⟩
        rw [indicator_of_mem h',Pi.one_apply]
        exact (measure_mono (subset_univ _)).trans (by rw [measure_univ]; exact le_self_add)
      · have hMass (i : Fin L) : |(L:ℝ)*m i-1|≤ε :=
          le_of_not_gt (fun hi ↦ hBad ⟨i,hi⟩)
        have hOut : p∉D := fun h ↦ hBad h.2
        rw [indicator_of_notMem hOut,zero_add]
        have hEq : (fun u ↦ (p,u)) ⁻¹' (F ⁻¹' E)=
          {u : U | ∃ j,z+3*(ε+t)< |ginibreHermitianForm (A j) (ginibreVectorOfBlockMass m u)-(A j).trace.re/N| } := by
          ext u
          change (p.1∈B ∧ ∃ j,z+3*(ε+t)< |ginibreEigenlineHermitianForm (A j)
            (ginibreEigenlineFromBlockDirections ((p.1,m),u)).2-(A j).trace.re/((W*L:ℕ):ℝ)|) ↔ _
          simp only [hBulk,true_and,ginibreEigenlineHermitianForm_fromBlockDirections,Nat.cast_mul,N,mem_ofPred_eq]
        rw [hEq]
        exact measure_ginibreConditionalHaarForm_family_tail L k hL' A hA hC m hm hm₁ hε ht hz hSmall hMass
    · have hEmpty : (fun u ↦ (p,u)) ⁻¹' (F ⁻¹' E)=∅ := by
        ext u
        apply iff_false_intro
        exact fun hu ↦ hBulk hu.1
      rw [hEmpty,measure_empty]
      exact zero_le
  change μ E≤μ D+K
  calc
    _ = (μ.prod κ).map F E := congrArg (fun ν : Measure T ↦ ν E) hLaw.symm
    _ = ∫⁻ p,κ ((fun u ↦ (p,u)) ⁻¹' (F ⁻¹' E)) ∂μ := by
      rw [Measure.map_apply hF hE,Measure.prod_apply (hF hE)]
    _ ≤ ∫⁻ p,D.indicator 1 p+K ∂μ := lintegral_mono_ae hTerm
    _ = _ := by
      have hI : Measurable (D.indicator (1:T→ℝ≥0∞)) := measurable_const.indicator hD
      have H : (∫⁻ p,D.indicator 1 p+K ∂μ)=(∫⁻ p,D.indicator 1 p ∂μ)+(∫⁻ _ : T,K ∂μ) :=
        lintegral_add_left hI _
      rw [H,lintegral_indicator_one hD,lintegral_const,measure_univ,mul_one]

end NHBandPoisson
