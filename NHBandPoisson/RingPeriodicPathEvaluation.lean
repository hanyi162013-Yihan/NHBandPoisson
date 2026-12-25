module

public import NHBandPoisson.PeriodicCircleRelativeAnchorProduct
public import NHBandPoisson.CriticalRingMassPathLaw

/-! Continuous evaluation on the circle for unit interval paths.
A linear endpoint correction extends it to nonperiodic paths. -/

@[expose] public noncomputable section

open Filter Set Metric
open scoped Topology

namespace NHBandPoisson

def ringPeriodicPathEval (f : C(unitInterval, ℝ)) : UnitAddCircle → ℝ :=
  AddCircle.liftIco 1 0 (fun u ↦ f (projIcc 0 1 zero_le_one u)-u*(f 1-f 0))

theorem ringPeriodicPathEval_coe {f : C(unitInterval, ℝ)} {u : ℝ} (hu : u ∈ Ico 0 1) :
    ringPeriodicPathEval f (u : UnitAddCircle) =
      f ⟨u,⟨hu.1,hu.2.le⟩⟩-u*(f 1-f 0) := by
  let x : unitInterval := ⟨u,⟨hu.1,hu.2.le⟩⟩
  unfold ringPeriodicPathEval
  rw [AddCircle.liftIco_coe_apply (by simpa only [zero_add] using hu),projIcc_of_mem _ x.property]

theorem continuous_ringPeriodicPathEval (f : C(unitInterval, ℝ)) :
    Continuous (ringPeriodicPathEval f) := by
  apply AddCircle.liftIco_zero_continuous
  · rw [projIcc_of_mem zero_le_one (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩),
      projIcc_of_mem zero_le_one (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)]
    change f 0 - 0*(f 1-f 0) = f 1 - 1*(f 1-f 0)
    ring
  · apply Continuous.continuousOn
    exact (f.continuous.comp continuous_projIcc).sub (continuous_id.mul continuous_const)

theorem dist_ringPeriodicPathEval_le (f g : C(unitInterval, ℝ)) (u : UnitAddCircle) :
    dist (ringPeriodicPathEval f u) (ringPeriodicPathEval g u) ≤ 3*dist f g := by
  let v : Ico (0:ℝ) (0+1) := AddCircle.equivIco 1 0 u
  have hv : (v:ℝ) ∈ Ico 0 1 := by simpa only [zero_add] using v.property
  have hu : ((v:ℝ):UnitAddCircle) = u := AddCircle.coe_equivIco
  rw [← hu,ringPeriodicPathEval_coe hv,ringPeriodicPathEval_coe hv,Real.dist_eq,dist_eq_norm]
  let t : unitInterval := ⟨v,⟨hv.1,hv.2.le⟩⟩
  have hEval (s : unitInterval) : |f s-g s| ≤ ‖f-g‖ := by
    simpa only [ContinuousMap.sub_apply,Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (f-g) s
  have h (s : ℝ) (hs : s = f 1-g 1-(f 0-g 0)) : |s| ≤ 2*‖f-g‖ := by
    rw [hs]
    exact (abs_sub _ _).trans (by linarith only [hEval 1,hEval 0])
  have he : f t-(v:ℝ)*(f 1-f 0)-(g t-(v:ℝ)*(g 1-g 0)) =
      (f t-g t)-(v:ℝ)*(f 1-g 1-(f 0-g 0)) := by ring
  change |f t-(v:ℝ)*(f 1-f 0)-(g t-(v:ℝ)*(g 1-g 0))| ≤ _
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hv.1]
  have hBound : (v:ℝ)*|f 1-g 1-(f 0-g 0)| ≤ 2*‖f-g‖ :=
    (mul_le_of_le_one_left (abs_nonneg _) hv.2.le).trans (h _ rfl)
  linarith only [hEval t,hBound]

theorem tendsto_ringPeriodicPathEval {ι : Type*} {l : Filter ι}
    {f : ι → C(unitInterval, ℝ)} {g : C(unitInterval, ℝ)} {u : ι → UnitAddCircle} {v : UnitAddCircle}
    (hf : Tendsto f l (𝓝 g)) (hu : Tendsto u l (𝓝 v)) :
    Tendsto (fun n ↦ ringPeriodicPathEval (f n) (u n)) l (𝓝 (ringPeriodicPathEval g v)) := by
  have hConst : Tendsto (fun _ : ι ↦ g) l (𝓝 g) := tendsto_const_nhds
  have hVal : Tendsto (fun _ : ι ↦ ringPeriodicPathEval g v) l (𝓝 (ringPeriodicPathEval g v)) :=
    tendsto_const_nhds
  have hF := (hf.dist hConst).const_mul (3:ℝ)
  have hU := (((continuous_ringPeriodicPathEval g).tendsto v).comp hu).dist hVal
  have h := hF.add hU
  simp only [dist_self,mul_zero,zero_add,Function.comp_apply] at h
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) h
  exact (dist_triangle (ringPeriodicPathEval (f n) (u n)) (ringPeriodicPathEval g (u n)) _).trans
    (add_le_add (dist_ringPeriodicPathEval_le (f n) g (u n)) le_rfl)

theorem continuous_ringPeriodicPathEval_at (u : UnitAddCircle) :
    Continuous (fun f : C(unitInterval, ℝ) ↦ ringPeriodicPathEval f u) :=
  continuous_iff_continuousAt.mpr fun _ ↦ tendsto_ringPeriodicPathEval continuousAt_id tendsto_const_nhds

theorem ringPeriodicPathEval_at_site {L : ℕ} {f : C(unitInterval, ℝ)}
    (hf : f 1 = f 0) (j : Fin L) :
    ringPeriodicPathEval f (blockCoordinate j : UnitAddCircle) = f (quadraticRingSiteTime j) := by
  have hL : 0 < L := j.pos
  have hW : (0:ℝ) < L := Nat.cast_pos.mpr hL
  have hj : blockCoordinate j ∈ Ico 0 1 := ⟨div_nonneg (Nat.cast_nonneg _) hW.le,
    (div_lt_one hW).mpr (Nat.cast_lt.mpr j.isLt)⟩
  rw [ringPeriodicPathEval_coe hj,hf,sub_self,mul_zero,sub_zero]
  rfl

theorem exists_ringSiteTime_tendsto_circle
    (L : ℕ → ℕ) (hL : ∀ n, 0 < L n) (hLen : Tendsto L atTop atTop) (u : UnitAddCircle) :
    ∃ j : ∀ n, Fin (L n), Tendsto (fun n ↦ (blockCoordinate (j n) : UnitAddCircle)) atTop (𝓝 u) := by
  let v : Ico (0:ℝ) (0+1) := AddCircle.equivIco 1 0 u
  let t := (v:ℝ)
  have ht : t ∈ Ico 0 1 := by simpa only [zero_add] using v.property
  have hW (n : ℕ) : (0:ℝ) < L n := Nat.cast_pos.mpr (hL n)
  let j (n : ℕ) : Fin (L n) := ⟨⌊(L n:ℝ)*t⌋₊,by
    apply (Nat.floor_lt (mul_nonneg (hW n).le ht.1)).mpr
    simpa only [mul_one] using mul_lt_mul_of_pos_left ht.2 (hW n)⟩
  refine ⟨j,?_⟩
  have hLeft (n : ℕ) : blockCoordinate (j n) ≤ t :=
    (div_le_iff₀ (hW n)).mpr (by simpa only [mul_comm] using Nat.floor_le (mul_nonneg (hW n).le ht.1))
  have hRight (n : ℕ) : t-blockCoordinate (j n) ≤ ((L n:ℝ))⁻¹ := by
    rw [← one_div,le_div_iff₀ (hW n),sub_mul,blockCoordinate,div_mul_cancel₀ _ (hW n).ne']
    have h := Nat.lt_floor_add_one ((L n:ℝ)*t)
    change (L n:ℝ)*t < ((j n:ℕ):ℝ)+1 at h
    nlinarith only [h]
  have hInv : Tendsto (fun n ↦ ((L n:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hLen)
  have hT : Tendsto (fun n ↦ blockCoordinate (j n)) atTop (𝓝 t) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hInv
    rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (hLeft n))]
    exact hRight n
  have he : (t:UnitAddCircle) = u := AddCircle.coe_equivIco
  rw [← he]
  exact ((AddCircle.continuous_mk' (1:ℝ)).tendsto t).comp hT

end NHBandPoisson
