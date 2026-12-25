module

public import NHBandPoisson.JointPhaseAlignedProjection
public import NHBandPoisson.JointPhaseNoiseMoments

/-! Independent Gaussian coordinates supply the amplitude variables
and the projected transverse noise. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators Matrix ENNReal NNReal

namespace NHBandPoisson

variable {W n : ℕ}

def pathPhaseActiveAmplitude (p : PathPhaseSite W n × PathPhaseSite W n) : Prop :=
  OpenAdjacent p.1.1 p.2.1 ∧ p.1.2=0 ∧ p.2.2=0

instance (p : PathPhaseSite W n × PathPhaseSite W n) : Decidable (pathPhaseActiveAmplitude p) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def pathPhaseActiveAmplitudeEquiv (W n : ℕ) :
    PathPhaseAmplitudeEntry n ≃ {p : PathPhaseSite W n × PathPhaseSite W n // pathPhaseActiveAmplitude p} where
  toFun p := ⟨((p.val.1,0),(p.val.2,0)),⟨p.property,rfl,rfl⟩⟩
  invFun p := ⟨(p.val.1.1,p.val.2.1),p.property.1⟩
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext (Prod.ext rfl p.property.2.1.symm) (Prod.ext rfl p.property.2.2.symm))

def pathPhaseGaussianAmplitude (x : PathPhaseNoiseSample W n) : PathPhaseAmplitudeEntry n → ℂ :=
  fun p ↦ x ((p.val.1,0),(p.val.2,0))

theorem continuous_pathPhaseGaussianAmplitude :
    Continuous (pathPhaseGaussianAmplitude (W:=W) (n:=n)) :=
  continuous_pi (fun p ↦ continuous_apply ((p.val.1,0),(p.val.2,0)))

def pathPhaseMaskSupported (H : PathPhaseMatrix W n) : PathPhaseMatrix W n :=
  assembleOpen (pathPhaseSupportedValues H)

def pathPhaseComplementNoise
    (x : {p : PathPhaseSite W n × PathPhaseSite W n // ¬pathPhaseActiveAmplitude p} → ℂ) :
    PathPhaseMatrix W n :=
  Matrix.of fun p q ↦ if h : ¬pathPhaseActiveAmplitude (p,q) then x ⟨(p,q),h⟩ else 0

theorem continuous_pathPhaseComplementNoise :
    Continuous (pathPhaseComplementNoise (W:=W) (n:=n)) := by
  apply continuous_matrix
  intro p q
  unfold pathPhaseComplementNoise
  simp only [Matrix.of_apply]
  split
  · exact continuous_apply _
  · exact continuous_const

theorem pathPhaseProjectNoise_eq_of_eq_nonamplitude (u t : Fin (n+1) → ℝ) (H K : PathPhaseMatrix W n)
    (h : ∀ p q, OpenAdjacent p.1 q.1 → ¬(p.2=0 ∧ q.2=0) → H p q=K p q) :
    pathPhaseProjectNoise u t H=pathPhaseProjectNoise u t K := by
  ext p q
  by_cases ha : OpenAdjacent p.1 q.1
  · by_cases hp : p.2=0
    · by_cases hq : q.2=0
      · simp [pathPhaseProjectNoise,ha,hp,hq]
      · have hc : pathPhaseNoiseColumnCorrection u H p q=pathPhaseNoiseColumnCorrection u K p q := by
          unfold pathPhaseNoiseColumnCorrection
          congr 1
          apply Finset.sum_congr rfl
          intro b hb
          rw [h (b,0) q (Finset.mem_filter.mp hb).2 (fun hn ↦ hq hn.2)]
        simp [pathPhaseProjectNoise,ha,hp,hq,h p q ha (fun hh ↦ hq hh.2),hc]
    · by_cases hq : q.2=0
      · have hc : pathPhaseNoiseRowCorrection t H p q=pathPhaseNoiseRowCorrection t K p q := by
          unfold pathPhaseNoiseRowCorrection
          congr 1
          apply Finset.sum_congr rfl
          intro b hb
          rw [h p (b,0) (openAdjacent_comm.mp (Finset.mem_filter.mp hb).2) (fun hn ↦ hp hn.1)]
        simp [pathPhaseProjectNoise,ha,hp,hq,h p q ha (fun hh ↦ hp hh.1),hc]
      · simp [pathPhaseProjectNoise,ha,hp,hq,h p q ha (fun hh ↦ hp hh.1)]
  · simp [pathPhaseProjectNoise,ha]

theorem pathPhaseProjectNoise_maskSupported (u t : Fin (n+1) → ℝ) (H : PathPhaseMatrix W n) :
    pathPhaseProjectNoise u t (pathPhaseMaskSupported H)=pathPhaseProjectNoise u t H := by
  apply pathPhaseProjectNoise_eq_of_eq_nonamplitude
  intro p q hp _
  simp [pathPhaseMaskSupported,assembleOpen,pathPhaseSupportedValues,hp]

theorem pathPhaseProjectNoise_complement (u t : Fin (n+1) → ℝ) (x : PathPhaseNoiseSample W n) :
    pathPhaseProjectNoise u t (pathPhaseComplementNoise (fun p ↦ x p.val))=
      pathPhaseProjectNoise u t (pathPhaseNoiseMatrix x) := by
  apply pathPhaseProjectNoise_eq_of_eq_nonamplitude
  intro p q hp hn
  have h : ¬pathPhaseActiveAmplitude (p,q) := fun hh ↦ hn hh.2
  simp [pathPhaseComplementNoise,pathPhaseNoiseMatrix,h]

set_option maxHeartbeats 1800000 in
theorem lintegral_pathPhaseGaussianAmplitude_noise (σ : ℝ≥0) (u t : Fin (n+1) → ℝ)
    {F : (PathPhaseAmplitudeEntry n → ℂ) × PathPhaseMatrix W n → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x,F (pathPhaseGaussianAmplitude x,pathPhaseProjectNoise u t (pathPhaseNoiseMatrix x))
        ∂pathPhaseNoiseLaw W n σ)=
      ∫⁻ a, ∫⁻ x,F (a,pathPhaseProjectNoise u t (pathPhaseNoiseMatrix x))
        ∂pathPhaseNoiseLaw W n σ ∂Measure.pi (fun _ : PathPhaseAmplitudeEntry n ↦ circularGaussian σ) := by
  let I := PathPhaseSite W n × PathPhaseSite W n
  let p : I → Prop := pathPhaseActiveAmplitude
  let X := PathPhaseNoiseSample W n
  let μ := pathPhaseNoiseLaw W n σ
  let e := pathPhaseActiveAmplitudeEquiv W n
  let J := {i : I // p i}
  let K := {i : I // ¬p i}
  let μJ := Measure.pi (fun _ : J ↦ circularGaussian σ)
  let μK := Measure.pi (fun _ : K ↦ circularGaussian σ)
  let μA := Measure.pi (fun _ : PathPhaseAmplitudeEntry n ↦ circularGaussian σ)
  let c := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I ↦ ℂ) p
  let e' := MeasurableEquiv.piCongrLeft (fun _ : PathPhaseAmplitudeEntry n ↦ ℂ) e.symm
  have hc : MeasurePreserving c μ (μJ.prod μK) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : I ↦ circularGaussian σ) p
  have he : MeasurePreserving e' μJ μA :=
    measurePreserving_piCongrLeft (fun _ : PathPhaseAmplitudeEntry n ↦ circularGaussian σ) e.symm
  let N (b : K → ℂ) := pathPhaseProjectNoise u t (pathPhaseComplementNoise b)
  have hN : Measurable N := ((continuous_pathPhaseProjectNoise u t).comp continuous_pathPhaseComplementNoise).measurable
  let H (q : (J → ℂ) × (K → ℂ)) := F (e' q.1,N q.2)
  have hH : Measurable H := hF.comp (((e'.measurable.comp measurable_fst).prodMk (hN.comp measurable_snd)))
  have hA (x : X) : e' (c x).1=pathPhaseGaussianAmplitude x := by
    funext i
    change (MeasurableEquiv.piCongrLeft (fun _ : PathPhaseAmplitudeEntry n ↦ ℂ) e.symm)
      (c x).1 i=_
    calc
      _=(c x).1 (e i) := by
        simpa only [Equiv.symm_apply_apply] using
          (MeasurableEquiv.piCongrLeft_apply_apply e.symm (β:=fun _ : PathPhaseAmplitudeEntry n ↦ ℂ)
            (c x).1 (e i))
      _=_ := rfl
  have hC (x : X) : N (c x).2=pathPhaseProjectNoise u t (pathPhaseNoiseMatrix x) :=
    pathPhaseProjectNoise_complement u t x
  have hμK : MeasurePreserving (fun x : X ↦ (c x).2) μ μK :=
    (measurePreserving_snd (μ:=μJ) (ν:=μK)).comp hc
  calc
    _=∫⁻ x,H (c x) ∂μ := lintegral_congr (fun x ↦ by unfold H; rw [hA,hC])
    _=∫⁻ q,H q ∂μJ.prod μK := hc.lintegral_comp hH
    _=∫⁻ j, ∫⁻ b,F (e' j,N b) ∂μK ∂μJ := lintegral_prod _ hH.aemeasurable
    _=∫⁻ j, ∫⁻ x,F (e' j,pathPhaseProjectNoise u t (pathPhaseNoiseMatrix x)) ∂μ ∂μJ := by
      apply lintegral_congr
      intro j
      have hm : Measurable (fun b : K → ℂ ↦ F (e' j,N b)) :=
        hF.comp (measurable_const.prodMk hN)
      rw [← hμK.lintegral_comp hm]
      exact lintegral_congr fun x ↦ by rw [hC]
    _=_ := by
      let f (a : PathPhaseAmplitudeEntry n → ℂ) := ∫⁻ x,F (a,pathPhaseProjectNoise u t (pathPhaseNoiseMatrix x)) ∂μ
      have hN' : Measurable (fun x : X ↦ pathPhaseProjectNoise u t (pathPhaseNoiseMatrix x)) :=
        ((continuous_pathPhaseProjectNoise u t).comp continuous_pathPhaseNoiseMatrix).measurable
      have hf : Measurable f := (hF.comp (measurable_fst.prodMk (hN'.comp measurable_snd))).lintegral_prod_right'
      exact he.lintegral_comp hf

end NHBandPoisson
