module

public import NHBandPoisson.OpenBondEntryGroups

/-! A prescribed small bond has positive probability at each fixed
width. The probability of seeing none on a set of edges is a power. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal NNReal BigOperators

namespace NHBandPoisson

variable {W n : ℕ}

theorem entryLaw_ball_zero_pos (hW : 0<W) {t : ℝ} (ht : 0<t) :
    0<entryLaw W (Metric.ball 0 t) := by
  let σ := (6*(W : ℝ≥0))⁻¹
  have hσ : 0<σ := by unfold σ; positivity
  have hSupp : Function.support (circularGaussianDensity σ)=Set.univ := by
    ext z
    simp only [Function.mem_support,Set.mem_univ,iff_true,circularGaussianDensity_eq_ofReal hσ]
    apply ne_of_gt
    apply ENNReal.ofReal_pos.mpr
    unfold circularGaussianDensityReal
    have hR : (0:ℝ)<(σ : ℝ) := by exact_mod_cast hσ
    positivity
  rw [entryLaw_eq_circularGaussian]
  change 0<circularGaussian σ (Metric.ball 0 t)
  rw [circularGaussian_eq_withDensity hσ.ne',withDensity_apply _ Metric.isOpen_ball.measurableSet,
    setLIntegral_pos_iff (measurable_circularGaussianDensity σ),hSupp,Set.univ_inter]
  exact Metric.measure_ball_pos volume 0 ht

noncomputable def openBondSquareLaw (W : ℕ) : Measure ℝ :=
  (Measure.pi (fun _ : OpenBondEntry W ↦ entryLaw W)).map openBondSquareFromEntries

instance (W : ℕ) : IsProbabilityMeasure (openBondSquareLaw W) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_openBondSquareFromEntries W).aemeasurable).mpr inferInstance

theorem openBondSquareLaw_Iic_pos (hW : 0<W) {t : ℝ} (ht : 0<t) :
    0<openBondSquareLaw W (Set.Iic (t^2)) := by
  let a := t/(2*(W : ℝ))
  have hw : (0:ℝ)<W := by exact_mod_cast hW
  have ha : 0<a := div_pos ht (by positivity)
  let μ := Measure.pi (fun _ : OpenBondEntry W ↦ entryLaw W)
  let U := Set.univ.pi (fun _ : OpenBondEntry W ↦ Metric.ball (0:ℂ) a)
  have hU : 0<μ U := by
    unfold μ U
    rw [Measure.pi_pi]
    apply pos_iff_ne_zero.mpr
    exact Finset.prod_ne_zero_iff.mpr (fun _ _ ↦ (entryLaw_ball_zero_pos hW ha).ne')
  have hSub : U⊆openBondSquareFromEntries ⁻¹' Set.Iic (t^2) := by
    intro x hx
    have hMass (b : Bool) : matrixSquareMass (assembleOpenBond x b)≤t^2 := by
      unfold matrixSquareMass
      calc
        _ ≤ ∑ _j : Fin W, ∑ _i : Fin W, a^2 := by
          apply Finset.sum_le_sum
          intro j _
          apply Finset.sum_le_sum
          intro i _
          apply pow_le_pow_left₀ (norm_nonneg _)
          have h1 : x (b,i,j)∈Metric.ball (0:ℂ) a := (Set.mem_univ_pi.mp hx) (b,i,j)
          exact (show ‖assembleOpenBond x b i j‖<a from by
            simpa only [Metric.mem_ball,dist_zero_right,assembleOpenBond] using h1).le
        _ = ((W : ℝ)*a)^2 := by simp [nsmul_eq_mul]; ring
        _ ≤ t^2 := by
          have he : (W : ℝ)*a=t/2 := by unfold a; field_simp [hw.ne']
          rw [he]
          exact pow_le_pow_left₀ (by positivity) (by linarith) _
    exact max_le (hMass false) (hMass true)
  unfold openBondSquareLaw
  rw [Measure.map_apply (measurable_openBondSquareFromEntries W) measurableSet_Iic]
  exact hU.trans_le (measure_mono hSub)

theorem openBondSquareLaw_Ioi_lt_one (hW : 0<W) {t : ℝ} (ht : 0<t) :
    openBondSquareLaw W (Set.Ioi (t^2))<1 := by
  have h := openBondSquareLaw_Iic_pos hW ht
  have hc : (Set.Iic (t^2))ᶜ=Set.Ioi (t^2) := Set.compl_Iic
  rw [← hc,prob_compl_eq_one_sub measurableSet_Iic]
  exact ENNReal.sub_lt_self ENNReal.one_ne_top (by simp) h.ne'

def noSmallOpenBond (W : ℕ) (J : Finset (Fin n)) (s : ℝ) : Set (BandMatrix W (n+1)) :=
  {A | ∀ j∈J, s<openBondSquareProfile A j}

theorem noSmallOpenBond_isEvent (W : ℕ) (J : Finset (Fin n)) (s : ℝ) :
    IsOpenBondEvent (noSmallOpenBond W J s) := by
  classical
  let V (j : Fin n) := if j∈J then Set.Ioi s else Set.univ
  have hV : MeasurableSet (Set.univ.pi V) := by
    apply MeasurableSet.univ_pi
    intro j
    by_cases hj : j∈J <;> simp [V,hj,measurableSet_Ioi]
  have he : noSmallOpenBond W J s=openBondSquareProfile ⁻¹' Set.univ.pi V := by
    ext A
    simp only [noSmallOpenBond,Set.mem_ofPred_eq,Set.mem_preimage,Set.mem_univ_pi,V]
    constructor
    · intro h j
      by_cases hj : j∈J
      · simp [hj,h j hj]
      · simp [hj]
    · intro h j hj
      simpa [hj] using h j
  rw [he]
  exact isOpenBondEvent_preimage hV

theorem measure_noSmallOpenBond (W : ℕ) (J : Finset (Fin n)) (s : ℝ) :
    openMatrixLaw W (n+1) (noSmallOpenBond W J s)=
      (openBondSquareLaw W (Set.Ioi s))^J.card := by
  classical
  let V (j : Fin n) := if j∈J then Set.Ioi s else Set.univ
  have hV (j : Fin n) : MeasurableSet (V j) := by
    by_cases hj : j∈J <;> simp [V,hj,measurableSet_Ioi]
  have he : noSmallOpenBond W J s=openBondSquareProfile ⁻¹' Set.univ.pi V := by
    ext A
    simp only [noSmallOpenBond,Set.mem_ofPred_eq,Set.mem_preimage,Set.mem_univ_pi,V]
    constructor
    · intro h j
      by_cases hj : j∈J
      · simp [hj,h j hj]
      · simp [hj]
    · intro h j hj
      simpa [hj] using h j
  have h := measurePreserving_openBondSquareProfile W n
  have hM : MeasurePreserving (openBondSquareProfile (W := W) (n := n)) (openMatrixLaw W (n+1))
      (Measure.pi (fun _ : Fin n ↦ openBondSquareLaw W)) := h
  rw [he,← Measure.map_apply hM.measurable (MeasurableSet.univ_pi hV),hM.map_eq,Measure.pi_pi]
  have hg (j : Fin n) : openBondSquareLaw W (V j)=
      if j∈J then openBondSquareLaw W (Set.Ioi s) else 1 := by
    by_cases hj : j∈J <;> simp [V,hj]
  simp_rw [hg]
  rw [← Finset.prod_filter,show Finset.univ.filter (fun j ↦ j∈J)=J from by ext; simp,Finset.prod_const]

end NHBandPoisson
