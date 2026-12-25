module

public import NHBandPoisson.GrowingDensityPinnedGoodEvent
public import NHBandPoisson.PoissonDirectionOpenMax
public import NHBandPoisson.ColumnDensityScales

/-! Appendix C.1 for the ordinary deleted-row kernel. Reflection swaps
the two boundaries and negates the reversed increments. The physical
depth of a bond is invariant, so the marginal estimate remains valid
for a source at either end. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

theorem ae_direction_open_increments (hW : 0<W) (z : ℂ) (i : Site W (n+1)) :
    ∀ᵐ X ∂openMatrixLaw W (n+1),
      openKernelLogMassIncrements (pinnedRowCandidate X z i) =
      openKernelLogMassIncrements (revisedCoreColumn X z i) := by
  filter_upwards [ae_openShiftedPrincipalMinor_ne_zero hW z i,
    ae_open_shiftedBandMatrix_det_ne_zero hW z] with X hm hd
  have he := pinnedRowCandidate_eq_residual_smul_resolventColumn X z i hm hd
  have hr : pinnedRowResidual X z i≠0 := by
    intro h
    have hi := congrFun he i
    simp [h] at hi
  rw [he,openKernelLogMassIncrements_smul _ hr]
  rfl

theorem direction_open_increments_reverse (z : ℂ) (i : Site W (n+1))
    (X : BandMatrix W (n+1)) (e : Fin n) :
    openKernelLogMassIncrements (revisedCoreColumn (directionReverse X) z i) e =
      -openKernelLogMassIncrements (revisedCoreColumn X z (i.1.rev,i.2)) e.rev := by
  let τ := directionReverseSite W (n+1)
  let v := revisedCoreColumn X z (i.1.rev,i.2)
  have he : revisedCoreColumn (directionReverse X) z i=v ∘ τ := by
    rw [revisedCoreColumn,directionReverse,shiftedBandMatrix_submatrix_perm,Matrix.inv_submatrix_equiv]
    rfl
  have hm (a : Fin (n+1)) : blockMass (v ∘ τ) a=blockMass v a.rev := rfl
  rw [he,openKernelLogMassIncrements,openKernelLogMassIncrements,hm,hm,
    Fin.rev_succ,Fin.rev_castSucc,← Real.log_inv,inv_div]

theorem pathBondDepth_rev (e : Fin n) : pathBondDepth e.rev=pathBondDepth e := by
  simp only [pathBondDepth,Fin.val_rev]
  omega

theorem direction_open_increment_event_reverse (hW : 0<W) (z : ℂ) (i : Site W (n+1))
    (δ R : ℝ) :
    openMatrixLaw W (n+1) {X | openKernelLogMassIncrements (pinnedRowCandidate X z i) ∉
      growingDensityPinnedGoodEvent δ R} =
    openMatrixLaw W (n+1) {X | openKernelLogMassIncrements (pinnedRowCandidate X z (i.1.rev,i.2)) ∉
      growingDensityPinnedGoodEvent δ R} := by
  let P := directionReverse_law W (n+1)
  have hs : MeasurableSet {X | openKernelLogMassIncrements (pinnedRowCandidate X z i) ∉
      growingDensityPinnedGoodEvent δ R} :=
    ((measurable_openKernelLogMassIncrements W n).comp (measurable_pinnedRowCandidate_fixedParameter z i))
      (measurableSet_growingDensityPinnedGoodEvent n δ R).compl
  rw [← P.measure_preimage hs.nullMeasurableSet]
  apply measure_congr
  filter_upwards [P.quasiMeasurePreserving.ae (ae_direction_open_increments hW z i),
    ae_direction_open_increments hW z (i.1.rev,i.2)] with X h₁ h₂
  simp only [mem_preimage,mem_ofPred_eq,h₁,h₂,growingDensityPinnedGoodEvent,
    direction_open_increments_reverse,abs_neg]
  apply propext
  apply not_congr
  constructor
  · intro h e
    simpa only [Fin.rev_rev,pathBondDepth_rev] using h e.rev
  · intro h e
    simpa only [pathBondDepth_rev] using h e.rev

theorem direction_open_increment_event_marginal (k : ℕ) (z : ℂ) (i : Site (k+2) (n+1))
    {δ : ℝ} (hδ : 0<δ) (hz : z∈bulk δ) (hWide : 12≤δ*((k:ℝ)+2)) (R : ℝ) :
    openMatrixLaw (k+2) (n+1) {X | openKernelLogMassIncrements (pinnedRowCandidate X z i) ∉
      growingDensityPinnedGoodEvent δ R} =
    growingDensityPinnedMarginalMeasure k i.1 (‖z‖^2) (growingDensityPinnedGoodEvent δ R)ᶜ := by
  let S := (growingDensityPinnedGoodEvent (n:=n) δ R)ᶜ
  let F (X : BandMatrix (k+2) (n+1)) := openKernelLogMassIncrements (pinnedRowCandidate X z i)
  have hS : MeasurableSet S := (measurableSet_growingDensityPinnedGoodEvent n δ R).compl
  have hF : Measurable F := (measurable_openKernelLogMassIncrements _ _).comp
    (measurable_pinnedRowCandidate_fixedParameter _ _)
  change openMatrixLaw (k+2) (n+1) (F ⁻¹' S)=_
  rw [← lintegral_indicator_one hS,← lintegral_indicator_one (hF hS),
    ← probeKernelIncrement_law k z i.1 i.2 hδ ⟨sq_nonneg _,hz⟩ hWide (measurable_one.indicator hS)]
  apply lintegral_congr
  intro X
  by_cases h : F X ∈ S
  · rw [indicator_of_mem (mem_preimage.mpr h),indicator_of_mem h]
    rfl
  rw [indicator_of_notMem (show X∉F ⁻¹' S from h),indicator_of_notMem h]

/-- A simultaneous estimate at every bond. The threshold has no extra
dependence on distance to the deleted row. -/
theorem direction_open_increment_tail {δ P : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) (hP : 0≤P) :
    ∃ K>0, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, W≤n+1 → n+1≤W^2 →
      ∀ z∈bulk δ, ∀ i : Site W (n+1),
      openMatrixLaw W (n+1) {X | openKernelLogMassIncrements (pinnedRowCandidate X z i) ∉
        growingDensityPinnedGoodEvent δ (K*columnEta W)} ≤ ENNReal.ofReal ((W:ℝ)^(-P)) := by
  obtain ⟨d,K,C,hK,_,h⟩ := eventually_growingDensityPinnedMarginal_goodEvent hδ hδ'
    (by positivity : 0≤P+1)
  obtain ⟨M,hM⟩ := eventually_atTop.mp h
  have hat := tendsto_natCast_atTop_atTop (R:=ℝ)
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_ge_atTop (M+4*d+8),hat.eventually_ge_atTop C,
    hat.eventually_ge_atTop (12/δ)] with W hW hC hw n hn hn' z hz i
  obtain ⟨k,rfl⟩ : ∃ k,W=k+2 := ⟨W-2,by omega⟩
  have he : ((k+2:ℕ):ℝ)=(k:ℝ)+2 := by push_cast; rfl
  rw [he] at hw hC
  have hwide : 12≤δ*((k:ℝ)+2) := by rw [mul_comm]; exact (div_le_iff₀ hδ).mp hw
  have hq : ‖z‖^2 ∈ Icc 0 (1-δ) := ⟨sq_nonneg _,hz⟩
  have hsize : (n:ℝ)≤((k:ℝ)+2)^2 := by exact_mod_cast (show n≤(k+2)^2 by omega)
  have hs (j : Site (k+2) (n+1)) (hj : j.1.val+2*d+3≤n) :
      openMatrixLaw (k+2) (n+1) {X | openKernelLogMassIncrements (pinnedRowCandidate X z j) ∉
        growingDensityPinnedGoodEvent δ (K*columnEta (k+2))} ≤
      ENNReal.ofReal (((k+2:ℕ):ℝ)^(-P)) := by
    rw [direction_open_increment_event_marginal _ z j hδ hz hwide,columnEta,he]
    let μ := growingDensityPinnedMarginalMeasure k j.1 (‖z‖^2)
    have : IsProbabilityMeasure μ := isProbabilityMeasure_growingDensityPinnedMarginalMeasure
      k z j.1 hδ hq hwide
    let R := K*Real.sqrt (Real.log (2*((k:ℝ)+2))/((k:ℝ)+2))
    let S := (growingDensityPinnedGoodEvent (n:=n) δ R)ᶜ
    have hu : μ.real S ≤ C*((k:ℝ)+2)^(-(P+1)) :=
      (hM k (by omega) _ hj _ hq hsize).2.2
    change μ S≤_
    rw [← ofReal_measureReal (measure_ne_top μ S)]
    apply ENNReal.ofReal_le_ofReal
    refine hu.trans ((mul_le_mul_of_nonneg_right hC (by positivity)).trans_eq ?_)
    rw [mul_comm,← Real.rpow_add_one (by positivity : (k:ℝ)+2≠0),show -(P+1)+1= -P by ring]
  by_cases hi : i.1.val+2*d+3≤n
  · exact hs i hi
  rw [direction_open_increment_event_reverse (by omega)]
  exact hs _ (by simp only [Fin.val_rev]; omega)

theorem direction_open_increment_regularity {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ θ∈Ioo (0:ℝ) 1, ∀ P : ℝ, 0≤P → ∃ C>0,
      ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, W≤n+1 → n+1≤W^2 →
      ∀ z∈bulk δ, ∀ i : Site W (n+1),
      openMatrixLaw W (n+1) {X | ∃ e : Fin n, C*(columnEta W+θ^pathBondDepth e) <
        |openKernelLogMassIncrements (pinnedRowCandidate X z i) e|} ≤
          ENNReal.ofReal ((W:ℝ)^(-P)) := by
  let θ := 14/(14+δ/1000)
  have ht : 0<θ := by unfold θ; positivity
  have ht' : θ<1 := (div_lt_one (by positivity)).mpr (by linarith)
  refine ⟨θ,⟨ht,ht'⟩,fun P hP ↦ ?_⟩
  obtain ⟨K,hK,h⟩ := direction_open_increment_tail hδ hδ' hP
  let C := max K (Real.log 20)
  have hC : 0<C := hK.trans_le (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with W h n hn hn' z hz i
  refine (measure_mono ?_).trans (h n hn hn' z hz i)
  rintro X ⟨e,he⟩ hgood
  refine he.not_ge ((hgood e).trans (max_le ?_ ?_))
  · exact mul_le_mul (le_max_left _ _) (le_add_of_nonneg_right (by positivity))
      (Real.sqrt_nonneg _) hC.le
  exact mul_le_mul (le_max_right _ _) (le_add_of_nonneg_left (Real.sqrt_nonneg _))
    (by positivity) hC.le

end NHBandPoisson
