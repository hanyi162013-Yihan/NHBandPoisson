module

public import NHBandPoisson.CrossoverRankOnePhysicalFreeRegularTest
public import NHBandPoisson.CrossoverRankOneAngularWindingIntegral

/-! The exact principal angle chart of the Haar winding integral is
a translate of the zero-sum free angular coordinates. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "V" => Fin l→ℝ

theorem crossoverRankOneRealWindingArray_translate_free
    (m : ℤ) (b y : V) :
    crossoverRankOneRealWindingArray m (fun i ↦ y i+crossoverRankOneWindingMean (l+1) m)=
      crossoverRankOneFreeAngularArray m (b,y) := by
  let d := crossoverRankOneWindingMean (l+1) m
  have hd : (l+1:ℝ)*d=2*Real.pi*(m:ℝ) := by
    unfold d crossoverRankOneWindingMean
    have h : (((l+1:ℕ):ℝ))≠0 := by positivity
    rw [← Nat.cast_add_one,mul_comm]
    exact div_mul_cancel₀ _ h
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [crossoverRankOneRealWindingArray,crossoverRankOneFreeAngularArray,crossoverRankOneFreeArray,
      Fin.snoc_last,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    change 2*Real.pi*(m:ℝ)-(∑ i : Fin l,y i+(l:ℝ)*d)=-∑ i : Fin l,y i+d
    linarith only [hd]
  · simp only [crossoverRankOneRealWindingArray,crossoverRankOneFreeAngularArray,crossoverRankOneFreeArray,Fin.snoc_castSucc]

def crossoverArcCenteredOpenWindingChart (m : ℤ) : Set V :=
  {y | ∀ i : J, crossoverRankOneFreeAngularArray m (0,y) i∈Ioc (-Real.pi) Real.pi}

theorem measurableSet_crossoverArcCenteredOpenWindingChart (m : ℤ) :
    MeasurableSet (crossoverArcCenteredOpenWindingChart (l:=l) m) := by
  unfold crossoverArcCenteredOpenWindingChart
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i ↦ measurableSet_Ioc.preimage ?_
  exact (continuous_apply i).measurable.comp
    ((continuous_crossoverRankOneFreeAngularArray m).measurable.comp (measurable_const.prodMk measurable_id))

theorem mem_crossoverArcCenteredOpenWindingChart_of_small (m : ℤ) (b y : V)
    {ρ : ℝ} (hρ : ρ<Real.pi) (hy : ∀ i, |crossoverRankOneFreeAngularArray m (b,y) i|≤ρ) :
    y∈crossoverArcCenteredOpenWindingChart m := by
  intro i
  have h := abs_le.mp (hy i)
  exact ⟨(neg_lt_neg hρ).trans_le h.1,h.2.trans hρ.le⟩

theorem setIntegral_crossoverArcWinding_translate_free
    (m : ℤ) (b : V) (g : (J→ℝ)→ℂ) :
    (∫ y in crossoverRankOneOpenWindingChart m,g (crossoverRankOneRealWindingArray m y))=
      ∫ y in crossoverArcCenteredOpenWindingChart m,g (crossoverRankOneFreeAngularArray m (b,y)) := by
  let d : V := fun _ ↦ crossoverRankOneWindingMean (l+1) m
  let e := MeasurableEquiv.addLeft d
  have he : MeasurePreserving e (volume : Measure V) volume := measurePreserving_add_left volume d
  have hE (y : V) : crossoverRankOneRealWindingArray m (e y)=crossoverRankOneFreeAngularArray m (b,y) := by
    change crossoverRankOneRealWindingArray m (d+y)=_
    rw [add_comm d y]
    exact crossoverRankOneRealWindingArray_translate_free m b y
  have hM (y : V) : e y∈crossoverRankOneOpenWindingChart m ↔ y∈crossoverArcCenteredOpenWindingChart m := by
    change (∀ i,crossoverRankOneRealWindingArray m (e y) i∈Ioc (-Real.pi) Real.pi) ↔ _
    rw [hE]
    rfl
  rw [← integral_indicator (measurableSet_crossoverRankOneOpenWindingChart _),
    ← integral_indicator (measurableSet_crossoverArcCenteredOpenWindingChart _),
    ← he.integral_comp e.measurableEmbedding]
  apply integral_congr_ae
  refine ae_of_all _ fun y ↦ ?_
  dsimp only
  by_cases hy : y∈crossoverArcCenteredOpenWindingChart m
  · rw [indicator_of_mem ((hM y).mpr hy),indicator_of_mem hy,hE]
  · rw [indicator_of_notMem (mt (hM y).mp hy),indicator_of_notMem hy]

end NHBandPoisson
