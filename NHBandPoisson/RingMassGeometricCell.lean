module

public import NHBandPoisson.RingIncrementPathCell
public import NHBandPoisson.QuadraticRingMassIncrementMoments
public import NHBandPoisson.CriticalRingCircleMassReflection
public import NHBandPoisson.CircleMassCovarianceFourierSeries

/-! The finite mass readout is the geometric interpolant of the
physical block masses on each ring cell, including the closing cell. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

def unitIntervalRingCellTime {L : ℕ} (j : Fin L) (θ : unitInterval) : unitInterval :=
  ⟨((j.val:ℝ)+(θ:ℝ))/(L:ℝ),
    div_nonneg (add_nonneg (Nat.cast_nonneg _) θ.2.1) (Nat.cast_nonneg _),
    (div_le_one (Nat.cast_pos.mpr j.pos)).mpr
      (add_le_add (le_refl (j.val:ℝ)) θ.2.2 |>.trans (by exact_mod_cast Nat.succ_le_of_lt j.isLt))⟩

theorem unitIntervalRingCellTime_zero {L : ℕ} (j : Fin L) :
    unitIntervalRingCellTime j 0 = quadraticRingSiteTime j := by
  apply Subtype.ext
  change ((j.val:ℝ)+0)/(L:ℝ) = (j.val:ℝ)/(L:ℝ)
  rw [add_zero]

theorem coe_unitIntervalRingCellTime {L : ℕ} (j : Fin L) (θ : unitInterval) :
    ((unitIntervalRingCellTime j θ:ℝ):UnitAddCircle) =
      (blockCoordinate j:UnitAddCircle)+(((θ:ℝ)/(L:ℝ):ℝ):UnitAddCircle) := by
  rw [← AddCircle.coe_add]
  change ((((j.val:ℝ)+(θ:ℝ))/(L:ℝ):ℝ):UnitAddCircle) =
    ((((j.val:ℝ)/(L:ℝ))+((θ:ℝ)/(L:ℝ)):ℝ):UnitAddCircle)
  rw [add_div]

theorem blockCoordinate_one_eq_inv {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    blockCoordinate (1:Fin L) = 1/(L:ℝ) := by
  have h1 : (1:Fin L).val = 1 := by
    simp [Nat.mod_eq_of_lt (show 1 < L by omega)]
  unfold blockCoordinate
  rw [h1,Nat.cast_one]

theorem coe_unitIntervalRingCellTime_one {L : ℕ} [NeZero L] (hL : 2 ≤ L) (j : Fin L) :
    ((unitIntervalRingCellTime j 1:ℝ):UnitAddCircle) = (blockCoordinate (j+1):UnitAddCircle) := by
  rw [coe_unitIntervalRingCellTime,coe_blockCoordinate_add,blockCoordinate_one_eq_inv hL]
  rfl

theorem ringIncrementPathReadout_ringCellTime_affine {L : ℕ} (c : ℝ) (y : RingIncrements L)
    (j : Fin L) (θ : unitInterval) :
    let F := ringIncrementPathReadout L c y
    F (unitIntervalRingCellTime j θ) =
      (1-(θ:ℝ))*F (unitIntervalRingCellTime j 0)+(θ:ℝ)*F (unitIntervalRingCellTime j 1) := by
  intro F
  have hT (s : unitInterval) : (L:ℝ)*(unitIntervalRingCellTime j s:ℝ) = (j.val:ℝ)+(s:ℝ) := by
    change (L:ℝ)*(((j.val:ℝ)+(s:ℝ))/(L:ℝ)) = _
    field_simp [(Nat.cast_pos.mpr j.pos : (0:ℝ) < L).ne']
  have hRead (s : unitInterval) :
      F (unitIntervalRingCellTime j s) = c*((∑ i ∈ prefixBonds j, y.val i)+(s:ℝ)*y.val j) := by
    unfold F
    rw [ringIncrementPathReadout_cell c y (unitIntervalRingCellTime j s) j
      (by rw [hT]; linarith only [s.2.1]) (by rw [hT]; linarith only [s.2.2]),hT]
    ring
  rw [hRead θ,hRead 0,hRead 1]
  change c*((∑ i ∈ prefixBonds j, y.val i)+(θ:ℝ)*y.val j) =
    (1-(θ:ℝ))*(c*((∑ i ∈ prefixBonds j, y.val i)+0*y.val j))+
      (θ:ℝ)*(c*((∑ i ∈ prefixBonds j, y.val i)+1*y.val j))
  ring

theorem ringScaledBlockMassPath_ringCellTime_geometric {L : ℕ} (c a : ℝ) (y : RingIncrements L)
    (j : Fin L) (θ : unitInterval) :
    let F := ringScaledBlockMassPath L a (ringIncrementPathReadout L c y)
    F (unitIntervalRingCellTime j θ) =
      Real.exp ((1-(θ:ℝ))*Real.log (F (unitIntervalRingCellTime j 0))+
        (θ:ℝ)*Real.log (F (unitIntervalRingCellTime j 1))) := by
  intro F
  let f := ringIncrementPathReadout L c y
  let u (s : unitInterval) := unitIntervalRingCellTime j s
  let g (s : unitInterval) := Real.log (F (u s))
  have hG (s : unitInterval) : g s = g 0+a*(f (u s)-f (u 0)) := by
    have h := log_ringScaledBlockMassPath_sub j.pos a f (u s) (u 0)
    change g s-g 0 = _ at h
    linarith only [h]
  have hAffine := ringIncrementPathReadout_ringCellTime_affine c y j θ
  change f (u θ) = (1-(θ:ℝ))*f (u 0)+(θ:ℝ)*f (u 1) at hAffine
  have hLog : g θ = (1-(θ:ℝ))*g 0+(θ:ℝ)*g 1 := by
    rw [hG θ,hG 1,hAffine]
    ring
  change F (u θ) = Real.exp ((1-(θ:ℝ))*g 0+(θ:ℝ)*g 1)
  rw [← hLog]
  exact (Real.exp_log (ringScaledBlockMassPath_pos j.pos a f (u θ))).symm

def ringMassGeometricCellValue {L : ℕ} [NeZero L] (x : Fin L → ℝ)
    (j : Fin L) (θ : unitInterval) : ℝ :=
  Real.exp ((1-(θ:ℝ))*Real.log (x j)+(θ:ℝ)*Real.log (x (j+1)))

theorem measurable_ringMassGeometricCellValue {L : ℕ} [NeZero L] (j : Fin L) (θ : unitInterval) :
    Measurable (fun x ↦ ringMassGeometricCellValue x j θ) :=
  Real.measurable_exp.comp (((Real.measurable_log.comp (measurable_pi_apply j)).const_mul _).add
    ((Real.measurable_log.comp (measurable_pi_apply (j+1))).const_mul _))

theorem ringPeriodicPath_ringScaledBlockMass_geometricCell {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) (c a : ℝ) (y : RingIncrements L) (j : Fin L) (θ : unitInterval) :
    let F := ringScaledBlockMassPath L a (ringIncrementPathReadout L c y)
    let f := ringPeriodicPath F
    f ((unitIntervalRingCellTime j θ:ℝ):UnitAddCircle) =
      ringMassGeometricCellValue (fun i ↦ f (blockCoordinate i:UnitAddCircle)) j θ := by
  intro F f
  have hLoop : F 1 = F 0 := by
    unfold F ringScaledBlockMassPath
    simp only [ContinuousMap.smul_apply,smul_eq_mul,exponentialPath_apply,ringIncrementPathReadout_zero,
      ringIncrementPathReadout_one]
  rw [show f (((unitIntervalRingCellTime j θ):ℝ):UnitAddCircle) = F (unitIntervalRingCellTime j θ)
    from ringPeriodicPath_apply_coe_of_loop F hLoop _]
  have h₀ : F (unitIntervalRingCellTime j 0) = f (blockCoordinate j:UnitAddCircle) := by
    rw [unitIntervalRingCellTime_zero]
    exact (ringPeriodicPathEval_at_site hLoop j).symm
  have h₁ : F (unitIntervalRingCellTime j 1) = f (blockCoordinate (j+1):UnitAddCircle) := by
    rw [← coe_unitIntervalRingCellTime_one hL j]
    exact (ringPeriodicPath_apply_coe_of_loop F hLoop _).symm
  have h := ringScaledBlockMassPath_ringCellTime_geometric c a y j θ
  change F (unitIntervalRingCellTime j θ) =
    Real.exp ((1-(θ:ℝ))*Real.log (F (unitIntervalRingCellTime j 0))+
      (θ:ℝ)*Real.log (F (unitIntervalRingCellTime j 1))) at h
  rw [h,h₀,h₁]
  rfl

theorem exists_unitIntervalRingCellTime_eq {L : ℕ} [NeZero L] (t : unitInterval) :
    ∃ (j : Fin L) (θ : unitInterval), unitIntervalRingCellTime j θ = t := by
  let j := quadraticRingLowerSite L (NeZero.pos L) t
  obtain ⟨h₁,h₂⟩ := quadraticRingLowerSite_cell L (NeZero.pos L) t
  let s := (L:ℝ)*(t:ℝ)-(j.val:ℝ)
  let θ : unitInterval := ⟨s,sub_nonneg.mpr h₁,(sub_le_iff_le_add).mpr (by simpa only [add_comm] using h₂)⟩
  refine ⟨j,θ,Subtype.ext ?_⟩
  change ((j.val:ℝ)+((L:ℝ)*(t:ℝ)-(j.val:ℝ)))/(L:ℝ) = (t:ℝ)
  field_simp [(Nat.cast_pos.mpr (NeZero.pos L) : (0:ℝ) < L).ne']
  ring

theorem exists_circle_ringCellTime_repr {L : ℕ} [NeZero L] (u : UnitAddCircle) :
    ∃ (j : Fin L) (θ : unitInterval), ((unitIntervalRingCellTime j θ:ℝ):UnitAddCircle) = u := by
  let a : Ico (0:ℝ) (0+1) := AddCircle.equivIco 1 0 u
  let t : unitInterval := ⟨a.1,a.2.1,by simpa only [zero_add] using a.2.2.le⟩
  obtain ⟨j,θ,h⟩ := exists_unitIntervalRingCellTime_eq (L := L) t
  exact ⟨j,θ,h ▸ AddCircle.coe_equivIco⟩

end NHBandPoisson
