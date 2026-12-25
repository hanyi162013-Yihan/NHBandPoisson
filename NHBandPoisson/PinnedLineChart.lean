module

public import NHBandPoisson.LogMassIntensity

/-! Recover a unit eigenline and its block masses from free chart coordinates. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

variable {W ℓ m n : ℕ}

/-- A representative obtained by setting the Euclidean norm to one. -/
noncomputable def unitLineRepresentative (v : BandVector W ℓ) : BandVector W ℓ :=
  ((Real.sqrt (totalMass v))⁻¹ : ℝ) • v

theorem measurable_unitLineRepresentative : Measurable (unitLineRepresentative (W := W) (ℓ := ℓ)) := by
  unfold unitLineRepresentative
  exact ((continuous_totalMass.sqrt.measurable).inv).smul measurable_id

theorem totalMass_unitLineRepresentative {v : BandVector W ℓ} (hv : v ≠ 0) :
    totalMass (unitLineRepresentative v) = 1 := by
  change totalMass (((((Real.sqrt (totalMass v))⁻¹ : ℝ) : ℂ)) • v) = 1
  rw [totalMass_smul, Complex.norm_of_nonneg (by positivity), inv_pow,
    Real.sq_sqrt (totalMass_pos hv).le, inv_mul_cancel₀ (totalMass_pos hv).ne']

theorem blockMass_unitLineRepresentative {v : BandVector W (n + 1)} (hv : v ≠ 0) (b : Fin (n + 1)) :
    blockMass (unitLineRepresentative v) b = blockMass v b / totalMass v := by
  change blockMass (((((Real.sqrt (totalMass v))⁻¹ : ℝ) : ℂ)) • v) b = _
  rw [blockMass_smul, Complex.norm_of_nonneg (by positivity), inv_pow,
    Real.sq_sqrt (totalMass_pos hv).le, div_eq_mul_inv, mul_comm]

theorem lineProjector_unitLineRepresentative_smul {v : BandVector W ℓ} (hv : totalMass v = 1)
    {c : ℂ} (hc : c ≠ 0) : lineProjector (unitLineRepresentative (c • v)) = lineProjector v := by
  have hne : c • v ≠ 0 := by
    intro h
    have hmass := totalMass_smul c v
    rw [h, hv, mul_one] at hmass
    have hzero : totalMass (0 : BandVector W ℓ) = 0 := by simp [totalMass, blockMass]
    exact (sq_pos_of_pos (norm_pos_iff.mpr hc)).ne' (hmass.symm.trans hzero)
  let d : ℂ := ((Real.sqrt (totalMass (c • v)))⁻¹ : ℝ)
  have he : unitLineRepresentative (c • v) = (d * c) • v := by
    change d • (c • v) = (d * c) • v
    exact (mul_smul _ _ _).symm
  have hnorm := totalMass_smul (d * c) v
  rw [← he, totalMass_unitLineRepresentative hne, hv, mul_one] at hnorm
  rw [he, lineProjector_smul_of_unit v hnorm.symm]

/-- The pinned vector corresponding to the free complex coordinates. -/
noncomputable def freeBlockChartVector (p : FreeBlockChart m n) : BandVector (m + 1) (n + 1) :=
  fun i ↦ (@Fin.cons n (fun _ ↦ Fin (m + 1) → ℂ) (Fin.cons (1 : ℂ) p.1) p.2 i.1) i.2

theorem measurable_freeBlockChartVector : Measurable (freeBlockChartVector (m := m) (n := n)) := by
  apply Measurable.of_eval
  rintro ⟨b,a⟩
  refine Fin.cases ?_ (fun j ↦ ?_) b
  · refine Fin.cases ?_ (fun i ↦ ?_) a
    · exact measurable_const
    · exact (measurable_pi_apply i).comp measurable_fst
  · exact (measurable_pi_apply a).comp ((measurable_pi_apply j).comp measurable_snd)

theorem freeBlockChartVector_ne_zero (p : FreeBlockChart m n) : freeBlockChartVector p ≠ 0 := by
  intro h
  have h' := congrFun h (0,0)
  change (1 : ℂ) = 0 at h'
  exact one_ne_zero h'

theorem freeBlockChartVector_spectralFreeBlockChart (x : BandVector (m + 1) (n + 1)) :
    freeBlockChartVector (spectralFreeBlockChart m n x).2 = pinnedVector (0,0) x := by
  funext i
  obtain ⟨b,a⟩ := i
  refine Fin.cases ?_ (fun j ↦ ?_) b
  · refine Fin.cases ?_ (fun i ↦ ?_) a
    · exact (pinnedVector_at_pin _ _).symm
    · have h : ((0 : Fin (n + 1)), i.succ) ≠ (0,0) :=
        fun e ↦ Fin.succ_ne_zero i (congrArg Prod.snd e)
      rw [pinnedVector, ite_eq_right h]
      rfl
  · have h : (j.succ, a) ≠ (0,0) := fun e ↦ Fin.succ_ne_zero j (congrArg Prod.fst e)
    rw [pinnedVector, ite_eq_right h]
    rfl

theorem separatedLogMassProfile_freeBlockChartVector (p : FreeBlockChart m n) :
    separatedLogMassProfile p = logMassProfile (freeBlockChartVector p) := by
  let E := spectralFreeBlockChart m n
  let x := E.symm (0,p)
  have hx : E x = (0,p) := E.apply_symm_apply _
  have hL : separatedLogMassProfile (E x).2 = _ := separatedLogMassProfile_eq m n x
  rw [← freeBlockChartVector_spectralFreeBlockChart, hx] at hL
  exact hL

theorem ae_blockMass_freeBlockChartVector_pos (m n : ℕ) :
    ∀ᵐ p : FreeBlockChart m n ∂volume, ∀ b, 0 < blockMass (freeBlockChartVector p) b := by
  let U := Fin n → Fin (m + 1) → ℂ
  let B := Fin m → ℂ
  have hcoord (j : Fin n) : ∀ᵐ q : U ∂volume, q j 0 ≠ 0 := by
    have hfirst : QuasiMeasurePreserving (fun q : U ↦ q j) volume volume := by
      rw [volume_pi]
      exact Measure.quasiMeasurePreserving_eval (fun _ : Fin n ↦ (volume : Measure (Fin (m + 1) → ℂ))) j
    have hsecond : QuasiMeasurePreserving (fun a : Fin (m + 1) → ℂ ↦ a 0) volume volume := by
      rw [volume_pi]
      exact Measure.quasiMeasurePreserving_eval (fun _ : Fin (m + 1) ↦ (volume : Measure ℂ)) 0
    have hzero : ∀ᵐ z : ℂ ∂volume, z ≠ 0 := by rw [ae_iff]; simp
    exact hfirst.ae (hsecond.ae hzero)
  have hnonzero : ∀ᵐ p : FreeBlockChart m n ∂volume, ∀ j, p.2 j 0 ≠ 0 := by
    change ∀ᵐ p : B × U ∂(volume : Measure B).prod volume, _
    rw [ae_all_iff]
    exact fun j ↦ Measure.quasiMeasurePreserving_snd.ae (hcoord j)
  filter_upwards [hnonzero] with p hp b
  refine Fin.cases ?_ (fun j ↦ ?_) b
  · have h : (1 : ℝ) ≤ blockMass (freeBlockChartVector p) 0 := by
      have hsum := Finset.single_le_sum
        (f := fun a : Fin (m + 1) ↦ ‖freeBlockChartVector p (0,a)‖ ^ 2)
        (fun a _ ↦ sq_nonneg _) (Finset.mem_univ 0)
      simpa only [blockMass, freeBlockChartVector, Fin.cons_zero, norm_one, one_pow] using hsum
    exact zero_lt_one.trans_le h
  · have h₀ : freeBlockChartVector p (j.succ,0) ≠ 0 := hp j
    exact (sq_pos_of_pos (norm_pos_iff.mpr h₀)).trans_le
      (Finset.single_le_sum (f := fun a : Fin (m + 1) ↦ ‖freeBlockChartVector p (j.succ,a)‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ 0))

/-- The unit projector arising from the free chart. -/
noncomputable def freeBlockChartLine (p : FreeBlockChart m n) : BandMatrix (m + 1) (n + 1) :=
  lineProjector (unitLineRepresentative (freeBlockChartVector p))

theorem measurable_freeBlockChartLine : Measurable (freeBlockChartLine (m := m) (n := n)) :=
  continuous_lineProjector.measurable.comp
    (measurable_unitLineRepresentative.comp measurable_freeBlockChartVector)

theorem ae_counting_freeBlockChartLine (hn : 4 ≤ n + 1) :
    ∀ᵐ p ∂rightEigenpairCountingMeasure (m + 1) (n + 1),
      freeBlockChartLine (spectralFreeBlockChart m n (pinnedCoordinates (0,0) p)).2 = p.2 := by
  unfold rightEigenpairCountingMeasure
  rw [ae_finsetSum_measure_iff]
  intro j _
  have h : Measurable (fun p : EigenpairMark (m + 1) (n + 1) ↦
      freeBlockChartLine (spectralFreeBlockChart m n (pinnedCoordinates (0,0) p)).2) :=
    measurable_freeBlockChartLine.comp (measurable_snd.comp
      ((spectralFreeBlockChart m n).measurable.comp (measurable_pinnedCoordinates (0,0))))
  have hset : MeasurableSet {p : EigenpairMark (m + 1) (n + 1) |
      freeBlockChartLine (spectralFreeBlockChart m n (pinnedCoordinates (0,0) p)).2 = p.2} := by
    have heq : {p : EigenpairMark (m + 1) (n + 1) |
        freeBlockChartLine (spectralFreeBlockChart m n (pinnedCoordinates (0,0) p)).2 = p.2} =
        ⋂ r : Site (m + 1) (n + 1), ⋂ c : Site (m + 1) (n + 1),
        {p | freeBlockChartLine (spectralFreeBlockChart m n (pinnedCoordinates (0,0) p)).2 r c = p.2 r c} := by
      ext p
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun hp r c ↦ congrFun (congrFun hp r) c, fun hp ↦ funext fun r ↦ funext fun c ↦ hp r c⟩
    rw [heq]
    exact MeasurableSet.iInter fun r ↦ MeasurableSet.iInter fun c ↦
      measurableSet_eq_fun (h.eval_matrix (i := r) (j := c)) (measurable_snd.eval_matrix (i := r) (j := c))
  apply (ae_map_iff (measurable_indexedRightEigenpair j).aemeasurable hset).2
  have hm : 0 < m + 1 := by omega
  filter_upwards [ae_charpoly_separable (ℓ := n + 1) hm, ae_unit_rightEigenpair_coords_ne_zero hm hn] with A hA hg
  obtain ⟨v, hv, he, hP⟩ := orderedRightLine_spec hA j
  change freeBlockChartLine (spectralFreeBlockChart m n
    (pinnedCoordinates (0,0) (orderedEigenvalues A j, orderedRightLine A j))).2 = orderedRightLine A j
  rw [hP, freeBlockChartLine, freeBlockChartVector_spectralFreeBlockChart,
    pinnedVector_of_coordinates _ _ (hg _ _ hv he _),
    lineProjector_unitLineRepresentative_smul hv (inv_ne_zero (hg _ _ hv he _))]

end NHBandPoisson
