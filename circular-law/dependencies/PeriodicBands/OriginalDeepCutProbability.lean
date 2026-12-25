module

public import PeriodicBands.DisjointCutGeometry
public import PeriodicBands.DeepPacketScales
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure

/-! # The deep-cut probability in the original matrix sampling space

The label extraction is proved measure preserving from the iid law on all
matrix coordinates. No independence or distribution assertion is assumed.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

theorem iid_coordinate_restriction_measurePreserving
    {I J : Type*} [Fintype I] [Fintype J] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f : J → I) (hf : Function.Injective f) :
    MeasurePreserving (fun x : I → ℝ => fun j => x (f j))
      (Measure.pi (fun _ : I => μ)) (Measure.pi (fun _ : J => μ)) := by
  classical
  refine ⟨Measurable.of_eval (fun _ => measurable_pi_apply _), ?_⟩
  have hInd : iIndepFun (fun i : I => fun x : I → ℝ => x i) (Measure.pi (fun _ : I => μ)) :=
    iIndepFun_pi (fun _ => aemeasurable_id)
  have hMap := (hInd.precomp hf).map_fun_eq_pi_map
    (fun j => (measurable_pi_apply (f j)).aemeasurable)
  simpa only [(measurePreserving_eval (fun _ : I => μ) _).map_eq] using hMap

def crossingEnumeration (W : ℕ) : Fin (crossingLabelCount W) ≃ DirectedCrossing W :=
  (Fintype.equivFinOfCardEq (directedCrossing_card W)).symm

abbrev BandLabelArray (M W : ℕ) :=
  (Fin ((2 * W + 1) * M) × Fin ((2 * W + 1) * M)) → ℝ

def cutReadout (M W : ℕ) (x : BandLabelArray M W) : Fin M → Fin (crossingLabelCount W) → ℝ :=
  fun c k => x (cutLabel c (crossingEnumeration W k))

theorem cutReadout_measurePreserving (μ : Measure ℝ) [IsProbabilityMeasure μ] (M W : ℕ) :
    MeasurePreserving (cutReadout M W)
      (Measure.pi (fun _ : Fin ((2 * W + 1) * M) × Fin ((2 * W + 1) * M) => μ))
      (Measure.pi (fun _ : Fin M => Measure.pi (fun _ : Fin (crossingLabelCount W) => μ))) := by
  let f : Fin M × Fin (crossingLabelCount W) →
      Fin ((2 * W + 1) * M) × Fin ((2 * W + 1) * M) :=
    fun p => cutLabel p.1 (crossingEnumeration W p.2)
  have hf : Function.Injective f := by
    intro p q h
    have hp := cutLabel_injective M W (a₁ := (p.1, crossingEnumeration W p.2))
      (a₂ := (q.1, crossingEnumeration W q.2)) h
    have hc : p.1 = q.1 := congrArg (fun z : Fin M × DirectedCrossing W => z.1) hp
    have hd : crossingEnumeration W p.2 = crossingEnumeration W q.2 :=
      congrArg (fun z : Fin M × DirectedCrossing W => z.2) hp
    exact Prod.ext hc ((crossingEnumeration W).injective hd)
  have hRestrict := iid_coordinate_restriction_measurePreserving μ f hf
  have hCurry : MeasurePreserving (MeasurableEquiv.curry (Fin M) (Fin (crossingLabelCount W)) ℝ)
      (Measure.pi (fun _ : Fin M × Fin (crossingLabelCount W) => μ))
      (Measure.pi (fun _ : Fin M => Measure.pi (fun _ : Fin (crossingLabelCount W) => μ))) := by
    refine ⟨(MeasurableEquiv.curry _ _ _).measurable, ?_⟩
    simpa only [Measure.infinitePi_eq_pi] using
      (Measure.infinitePi_map_curry (fun _ : Fin M => fun _ : Fin (crossingLabelCount W) => μ))
  exact hCurry.comp hRestrict

def deepCut (M W : ℕ) (t : ℝ) (c : Fin M) : Set (BandLabelArray M W) :=
  {x | ∀ e, CrossesInteriorCut W (cutPosition W c) e → ENNReal.ofReal t ≤ nearZeroLoss (x e)}

def noDeepCut (M W : ℕ) (t : ℝ) : Set (BandLabelArray M W) :=
  {x | ∀ c : Fin M, x ∉ deepCut M W t c}

theorem deepCut_iff_small_labels (M W : ℕ) {t : ℝ} (ht : 0 < t)
    (c : Fin M) (x : BandLabelArray M W) :
    x ∈ deepCut M W t c ↔
      ∀ e, CrossesInteriorCut W (cutPosition W c) e → |x e| ≤ Real.exp (-t) := by
  simp only [deepCut, Set.mem_setOf_eq, nearZeroLoss_tail_iff ht]

theorem deepCut_iff_readout (M W : ℕ) (t : ℝ) (c : Fin M) (x : BandLabelArray M W) :
    x ∈ deepCut M W t c ↔ cutReadout M W x c ∈ deepPacket (crossingLabelCount W) t := by
  constructor
  · intro h k
    exact h _ (cutLabel_crosses c (crossingEnumeration W k))
  · intro h e he
    obtain ⟨d, rfl⟩ := (cutLabel_exhausts_crossings c e).mp he
    obtain ⟨k, rfl⟩ := (crossingEnumeration W).surjective d
    exact h k

theorem noDeepCut_eq_preimage (M W : ℕ) (t : ℝ) :
    noDeepCut M W t = cutReadout M W ⁻¹' noDeepPacket M (crossingLabelCount W) t := by
  ext x
  simp only [noDeepCut, mem_setOf_eq, noDeepPacket, mem_preimage, mem_pi, mem_univ,
    forall_const, mem_compl_iff, deepCut_iff_readout]

theorem noDeepCut_probability (μ : Measure ℝ) [IsProbabilityMeasure μ] (M W : ℕ) (t : ℝ) :
    (Measure.pi (fun _ : Fin ((2 * W + 1) * M) × Fin ((2 * W + 1) * M) => μ))
      (noDeepCut M W t) = (1 - nearZeroTail μ t ^ crossingLabelCount W) ^ M := by
  rw [noDeepCut_eq_preimage]
  have hMeas : MeasurableSet (noDeepPacket M (crossingLabelCount W) t) :=
    MeasurableSet.univ_pi (fun _ => (deepPacket_measurable _ _).compl)
  rw [(cutReadout_measurePreserving μ M W).measure_preimage hMeas.nullMeasurableSet]
  exact noDeepPacket_probability μ M (crossingLabelCount W) t

theorem noDeepCut_exponential_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (M W : ℕ) (t : ℝ) :
    (Measure.pi (fun _ : Fin ((2 * W + 1) * M) × Fin ((2 * W + 1) * M) => μ)).real
      (noDeepCut M W t) ≤ Real.exp (-(M : ℝ) * (nearZeroTail μ t).toReal ^ crossingLabelCount W) := by
  have hEq :
      (Measure.pi (fun _ : Fin ((2 * W + 1) * M) × Fin ((2 * W + 1) * M) => μ)).real
        (noDeepCut M W t) =
      (Measure.pi (fun _ : Fin M => Measure.pi (fun _ : Fin (crossingLabelCount W) => μ))).real
        (noDeepPacket M (crossingLabelCount W) t) := by
    unfold Measure.real
    rw [noDeepCut_probability, noDeepPacket_probability]
  rw [hEq]
  exact noDeepPacket_exponential_bound μ M (crossingLabelCount W) t

theorem original_deep_cut_paper_scale_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {W : ℕ} (hW : 0 < W) {t : ℝ} (ht : 64 ≤ t)
    (hq : t ^ (-(1 / (2 * (crossingLabelCount W : ℝ)))) ≤ (nearZeroTail μ t).toReal) :
    (Measure.pi (fun _ : Fin (paperCutDimension W t) × Fin (paperCutDimension W t) => μ)).real
      (noDeepCut (paperPacketCount t) W t) ≤ Real.exp (-Real.sqrt t / 32) := by
  apply (noDeepCut_exponential_bound μ (paperPacketCount t) W t).trans
  apply Real.exp_le_exp.mpr
  have hK : 0 < crossingLabelCount W := by dsimp [crossingLabelCount]; positivity
  have h := slow_tail_packet_intensity_lower hK ht hq
  linarith

end PeriodicBands
