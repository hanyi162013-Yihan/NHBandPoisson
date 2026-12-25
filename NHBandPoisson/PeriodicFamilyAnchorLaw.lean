module

public import NHBandPoisson.PeriodicSpectralSelectorAnchor

/-! A finite family of selected eigenlines has a common matrix
input, with independently sampled maximizing blocks given that input. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal Classical Matrix

namespace NHBandPoisson

theorem measurable_selectedReadout {Ω J X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSpace X] [Countable J] [MeasurableSingletonClass J]
    {s : Ω → J} (hs : Measurable s) {f : J → Ω → X} (hf : ∀ j, Measurable (f j)) :
    Measurable (fun x ↦ f (s x) x) := by
  have hF : Measurable (fun p : J × Ω ↦ f p.1 p.2) :=
    measurable_from_prod_countable_right hf
  exact hF.comp (hs.prodMk measurable_id)

variable {I : Type*} [Fintype I] {W L : ℕ} [NeZero L]

local notation "Index" => Fin (Fintype.card (Site W L))

def familyLineAnchorWeight (left : I → Bool) (select : I → BandMatrix W L → Index)
    (A : BandMatrix W L) (a : I → Fin L) : ℝ≥0∞ :=
  ∏ i, orientedLineMaximizerWeight (left i) A (select i A) (a i)

theorem measurable_familyLineAnchorWeight (left : I → Bool) {select : I → BandMatrix W L → Index}
    (hSelect : ∀ i, Measurable (select i)) (a : I → Fin L) :
    Measurable (fun A ↦ familyLineAnchorWeight left select A a) := by
  apply Finset.measurable_fun_prod
  intro i _
  exact measurable_selectedReadout (hSelect i)
    (fun j ↦ measurable_orientedLineMaximizerWeight (left i) j (a i))

theorem sum_familyLineAnchorWeight (left : I → Bool) (select : I → BandMatrix W L → Index)
    (A : BandMatrix W L) :
    ∑ a : I → Fin L, familyLineAnchorWeight left select A a = 1 := by
  unfold familyLineAnchorWeight
  rw [← Fintype.prod_sum]
  simp only [sum_orientedLineMaximizerWeight (NeZero.pos L), Finset.prod_const_one]

def familyLineAnchorLaw (left : I → Bool) (select : I → BandMatrix W L → Index) :
    Measure (BandMatrix W L × (I → Fin L)) :=
  Measure.sum fun a ↦ ((matrixLaw W L).withDensity (fun A ↦ familyLineAnchorWeight left select A a)).map
    (fun A ↦ (A, a))

theorem map_fst_familyLineAnchorLaw (left : I → Bool) {select : I → BandMatrix W L → Index}
    (hSelect : ∀ i, Measurable (select i)) :
    (familyLineAnchorLaw left select).map Prod.fst = matrixLaw W L := by
  ext U hU
  rw [familyLineAnchorLaw, Measure.map_sum measurable_fst.aemeasurable, Measure.sum_apply _ hU, tsum_fintype]
  have hTerm (a : I → Fin L) :
      (((matrixLaw W L).withDensity (fun A ↦ familyLineAnchorWeight left select A a)).map
        (fun A ↦ (A, a))).map Prod.fst U =
          ∫⁻ A in U, familyLineAnchorWeight left select A a ∂matrixLaw W L := by
    have hA : Measurable (fun A : BandMatrix W L ↦ (A, a)) := measurable_id.prodMk measurable_const
    rw [Measure.map_map measurable_fst hA, show Prod.fst ∘ (fun A : BandMatrix W L ↦ (A, a)) = id from rfl,
      Measure.map_id, withDensity_apply _ hU]
  simp_rw [hTerm]
  rw [← lintegral_finsetSum _ (fun a _ ↦ measurable_familyLineAnchorWeight left hSelect a)]
  simp_rw [sum_familyLineAnchorWeight]
  exact setLIntegral_one U

theorem isProbabilityMeasure_familyLineAnchorLaw (left : I → Bool) {select : I → BandMatrix W L → Index}
    (hSelect : ∀ i, Measurable (select i)) : IsProbabilityMeasure (familyLineAnchorLaw left select) :=
  (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp
    (map_fst_familyLineAnchorLaw left hSelect ▸ inferInstance)

theorem ae_familyLineAnchorLaw_supports_maximizers (left : I → Bool)
    {select : I → BandMatrix W L → Index} (hSelect : ∀ i, Measurable (select i)) :
    ∀ᵐ p ∂familyLineAnchorLaw left select, ∀ i,
      IsBlockMassMaximizer (markedBlockMass
        (orderedRightLine (if left i then p.1ᴴ else p.1) (select i p.1))) (p.2 i) := by
  let w (p : BandMatrix W L × (I → Fin L)) := familyLineAnchorWeight left select p.1 p.2
  have hw : Measurable w := measurable_from_prod_countable_left
    (fun a ↦ measurable_familyLineAnchorWeight left hSelect a)
  have hPos : ∀ᵐ p ∂familyLineAnchorLaw left select, w p ≠ 0 := by
    rw [familyLineAnchorLaw, Measure.ae_sum_iff]
    intro a
    have hG : Measurable (fun A : BandMatrix W L ↦ (A, a)) := measurable_id.prodMk measurable_const
    apply (ae_map_iff hG.aemeasurable (measurableSet_eq_fun hw measurable_const).compl).mpr
    rw [ae_withDensity_iff (measurable_familyLineAnchorWeight left hSelect a)]
    exact ae_of_all _ (fun _ h ↦ h)
  filter_upwards [hPos] with p hp i
  have hWeight : orientedLineMaximizerWeight (left i) p.1 (select i p.1) (p.2 i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp hp i (Finset.mem_univ i)
  have hm : p.2 i ∈ blockMaximizerSet (markedBlockMass
      (orderedRightLine (if left i then p.1ᴴ else p.1) (select i p.1))) := by
    by_contra h
    apply hWeight
    exact ite_eq_right h
  exact (Finset.mem_filter.mp hm).2

theorem ae_familyLineAnchorLaw_actualEigenlines (hW : 0 < W) (left : I → Bool)
    {select : I → BandMatrix W L → Index} (hSelect : ∀ i, Measurable (select i)) :
    ∀ᵐ p ∂familyLineAnchorLaw left select, ∀ i,
      let B := if left i then p.1ᴴ else p.1
      ∃ v : BandVector W L, totalMass v = 1 ∧ RightEigenpair B (orderedEigenvalues B (select i p.1)) v ∧
        orderedRightLine B (select i p.1) = lineProjector v ∧ IsBlockMassMaximizer (blockMass v) (p.2 i) := by
  have hAdj : ∀ᵐ A ∂matrixLaw W L, Aᴴ.charpoly.Separable := by
    have hs : ∀ᵐ A ∂(matrixLaw W L).map Matrix.conjTranspose, A.charpoly.Separable := by
      rw [matrixLaw_map_adjoint W L]
      exact ae_charpoly_separable hW
    exact (ae_map_iff (continuous_adjoint W L).measurable.aemeasurable
      measurableSet_charpoly_separable).mp hs
  have hSimple : ∀ᵐ p ∂familyLineAnchorLaw left select, p.1.charpoly.Separable ∧ p.1ᴴ.charpoly.Separable :=
    ae_of_ae_map measurable_fst.aemeasurable
      ((map_fst_familyLineAnchorLaw left hSelect).symm ▸ (ae_charpoly_separable hW).and hAdj)
  filter_upwards [hSimple, ae_familyLineAnchorLaw_supports_maximizers left hSelect] with p hS hMax i
  let B := if left i then p.1ᴴ else p.1
  have hB : B.charpoly.Separable := by cases hi : left i <;> simp [B, hi, hS.1, hS.2]
  obtain ⟨v, hv, hE, hP⟩ := orderedRightLine_spec hB (select i p.1)
  refine ⟨v, hv, hE, hP, ?_⟩
  have h := hMax i
  change IsBlockMassMaximizer (markedBlockMass (orderedRightLine B (select i p.1))) (p.2 i) at h
  simpa only [hP, IsBlockMassMaximizer, markedBlockMass_lineProjector] using h

theorem familyLineAnchorWeight_rotate (left : I → Bool) {select : I → BandMatrix W L → Index}
    (hInv : ∀ i b A, select i (rotateRingBlocks b A) = select i A)
    (b : Fin L) (a : I → Fin L) (A : BandMatrix W L) :
    familyLineAnchorWeight left select (rotateRingBlocks b A) a =
      familyLineAnchorWeight left select A (fun i ↦ a i + b) := by
  unfold familyLineAnchorWeight
  apply Finset.prod_congr rfl
  intro i _
  rw [hInv, orientedLineMaximizerWeight_rotate]

theorem map_familyWeightedMaximizers_rotate (left : I → Bool) {select : I → BandMatrix W L → Index}
    (hSelect : ∀ i, Measurable (select i)) (hInv : ∀ i b A, select i (rotateRingBlocks b A) = select i A)
    (b : Fin L) (a : I → Fin L) :
    ((matrixLaw W L).withDensity (fun A ↦ familyLineAnchorWeight left select A a)).map (rotateRingBlocks b) =
      (matrixLaw W L).withDensity (fun A ↦ familyLineAnchorWeight left select A (fun i ↦ a i - b)) := by
  have he : (fun A : BandMatrix W L ↦ familyLineAnchorWeight left select A a) =
      (fun A ↦ familyLineAnchorWeight left select A (fun i ↦ a i - b)) ∘ rotateRingBlocks b := by
    funext A
    change _ = familyLineAnchorWeight left select (rotateRingBlocks b A) (fun i ↦ a i - b)
    rw [familyLineAnchorWeight_rotate left hInv]
    simp only [sub_add_cancel]
  rw [he]
  exact map_withDensity_comp_of_measurePreserving (measurePreserving_rotateRingBlocks b)
    (measurable_familyLineAnchorWeight left hSelect _)

abbrev RelativeRingAnchors (I : Type*) (L : ℕ) [NeZero L] (i₀ : I) :=
  {a : I → Fin L // a i₀ = 0}

def familyAnchorRelativeEquiv (i₀ : I) : (I → Fin L) ≃ (RelativeRingAnchors I L i₀ × Fin L) where
  toFun a := (⟨fun i ↦ a i - a i₀, sub_self _⟩, a i₀)
  invFun p i := p.1.val i + p.2
  left_inv a := funext fun i ↦ sub_add_cancel (a i) (a i₀)
  right_inv p := by
    have h : p.1.val i₀ + p.2 = p.2 := by rw [p.1.property, zero_add]
    apply Prod.ext
    · apply Subtype.ext
      funext i
      change p.1.val i + p.2 - (p.1.val i₀ + p.2) = p.1.val i
      rw [h, add_sub_cancel_right]
    · exact h

end NHBandPoisson
