module

public import NHBandPoisson.CrossoverBulkMovingPositiveCost
public import NHBandPoisson.CrossoverBulkPhysicalFrameTightness
public import NHBandPoisson.CrossoverBulkPositiveSourceMoments

/-! The moving positive source converges in measure on the shrinking
regular chart of the exact clipped hierarchical law. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology ENNReal Matrix.Norms.L2Operator ComplexOrder

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "X[" l "]" => Fin l→HermitianMatrixCoordinates (k+1)

set_option maxHeartbeats 7500000 in
theorem exists_tendsto_measure_crossoverBulkClippedPositiveSource_moving_all_sources
    (a : ℕ→ℂ) {q₀ δ τ : ℝ} (hq₀ : 0≤q₀) (hδ : 0<δ) (hδ₁ : δ≤1)
    (hBulk : ∀ n,‖a n‖^2≤1-δ) (hQ : Tendsto (fun n ↦ ‖a n‖^2) atTop (𝓝 q₀))
    (l W : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hW : ∀ n,0<W n)
    (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop) (hτ : 0<τ)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ))
    (hK : ∀ n,(ginibreCyclicComplexRowCovariance (l n) (‖a n‖^2) (W n:ℝ)).PosDef)
    (s : ℕ→ℝ) (hs₀ : ∀ n,0≤s n) (hs : Tendsto s atTop (𝓝 0)) :
    let q n := ‖a n‖^2
    let x n := (ginibreFrameQuadraticReadoutEquiv (k+1) (l n)).symm
    ∃ ε₀>0,∀ ε>0,ε≤ε₀ →
      let κ n := (ginibreFrameHierarchicalLaw (l n) (q n) (W n) (hK n) (k+1)).withDensity
        (crossoverBulkPositiveClippedReferenceDensity ε (q n) (W n))
      ∀ (D : ℕ→M) (D₀ : M),Tendsto D atTop (𝓝 D₀) → (∀ n,(D n).trace=0) → D₀.trace=0 →
      ∀ e>0,Tendsto (fun n ↦ κ n {z : X[l n] |
        (∀ i,ginibreFrameCoordinateSize (ginibreFrameClosedTangentField (x n z) i)≤s n) ∧
        e < |crossoverSourcePositiveShiftedExponent (W n) (a n) (D n) (x n z)-
          crossoverSourcePositiveShiftedExponent (W n) (a n) D₀ (x n z)| }) atTop (𝓝 0) := by
  intro q x
  let A := τ+1
  have hA : 0≤A := by unfold A; positivity
  obtain ⟨ε₀,hε₀,M₀,hM₀,hQuartic⟩ := exists_lintegral_crossoverBulkTrueClippedQuartic_le (H:=A)
    hδ hδ₁ (show 0≤(1:ℝ) by norm_num) k
  refine ⟨ε₀,hε₀,?_⟩
  intro ε hε hCut κ D D₀ hD hDt hD₀ e he
  let Q n (z : X[l n]) := (W n:ℝ)*ginibreFrameFieldQuartic (ginibreFrameClosedTangentField (x n z))
  have hQm n : Measurable (Q n) := ((measurable_ginibreFrameFieldQuartic.comp
    measurable_ginibreFrameClosedTangentField).comp (x n).measurable).const_mul _
  have hGood := (hl.eventually_ge_atTop 2).and (hRatio.eventually_le_const (lt_add_one τ))
  have hM : ∀ᶠ n in atTop,(∫⁻ z,ENNReal.ofReal (Real.exp (Q n z)) ∂κ n)≤M₀ := by
    filter_upwards [hGood] with n hn
    let E := ginibreFrameQuadraticReadoutEquiv (k+1) (l n)
    have hMap : ((ginibreFrameTrueTangentMeasure k (l n) (W n) (q n)).restrict
        (ginibreFrameClippingBox ε)).map E=κ n :=
      map_crossoverBulkPositiveClippedReferenceDensity hδ hδ₁ (sq_nonneg ‖a n‖)
        (hBulk n) (W n) (hW n) ε (hK n)
    rw [← hMap,lintegral_map (hQm n).exp.ennreal_ofReal E.measurable]
    simpa only [Q,x,E,MeasurableEquiv.symm_apply_apply,one_mul] using
      hQuartic (show 3≤l n+1 by omega) (hW n) hn.2 (sq_nonneg ‖a n‖) (hBulk n) hε hCut
  obtain ⟨C,hC,hDiff⟩ := exists_abs_crossoverSourcePositiveShiftedExponent_sub_le k
  let entryNorm (T : M) := ‖fun i j ↦ T i j‖
  let V := entryNorm D₀
  have hDn : Tendsto (fun n ↦ entryNorm (D n-D₀)) atTop (𝓝 0) := by
    have hNorm : Tendsto (fun n ↦ ‖D n-D₀‖) atTop (𝓝 0) := by
      simpa only [sub_self,norm_zero] using (hD.sub_const D₀).norm
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (Matrix.norm_le_iff (norm_nonneg _)).mpr
      (fun i j ↦ norm_entry_le_ginibreL2OperatorNorm (D n-D₀) i j)) hNorm
  refine ENNReal.tendsto_nhds_zero.mpr fun η hη ↦ ?_
  obtain ⟨p,_,hp,hpη⟩ := ENNReal.lt_iff_exists_real_btwn.mp hη
  have hp₀ : 0<p := ENNReal.ofReal_pos.mp hp
  obtain ⟨B,hB,hTube⟩ := exists_crossoverBulkPositiveClipped_physicalFrameHeight_tube
    k q hq₀ hδ hδ₁ (fun _ ↦ sq_nonneg _) hBulk hQ l W hl hW hWide hτ hRatio hK ε (half_pos hp₀)
  let R := 2*(M₀.toReal+1)/p
  have hR : 0<R := by unfold R; positivity
  let P := 2*B^4*(k+1:ℝ)^2*(V+1)^2
  have hP : 0≤P := by unfold P; positivity
  let K₀ := 3*(P+C*Real.sqrt P*Real.sqrt R)
  have hMod : Tendsto (fun n ↦ K₀*entryNorm (D n-D₀)) atTop (𝓝 0) :=
    mul_zero K₀ ▸ hDn.const_mul K₀
  have hS := hs.eventually_le_const (show 0<min (1/160:ℝ) (1/(16*B^4)) by positivity)
  filter_upwards [hM,hGood,hTube,hS,hMod.eventually_le_const he,hDn.eventually_le_const one_pos]
    with n hm hn hBtail hsₙ hNear hDnear
  let E : Set X[l n] := (x n) ⁻¹' crossoverPhysicalFrameHeightExit B
  let G : Set X[l n] := {z | ENNReal.ofReal R≤ENNReal.ofReal (Real.exp (Q n z))}
  have hG : κ n G≤ENNReal.ofReal (p/2) := by
    refine (meas_ge_le_lintegral_div (hQm n).exp.ennreal_ofReal.aemeasurable
      (ENNReal.ofReal_pos.mpr hR).ne' ENNReal.ofReal_ne_top).trans ?_
    refine (ENNReal.div_le_div_right hm _).trans ?_
    rw [← ENNReal.ofReal_toReal hM₀,← ENNReal.ofReal_div_of_pos hR]
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_iff₀ hR).mpr
    have hEq : p/2*R=M₀.toReal+1 := by unfold R; field_simp [hp₀.ne']
    rw [hEq]
    exact le_add_of_nonneg_right zero_le_one
  refine (measure_mono (t := E∪G) ?_).trans ((measure_union_le _ _).trans ?_)
  · rintro z ⟨hStep,hFar⟩
    by_contra h
    have hFrame i : ‖ginibreFramePhysicalPrefix (x n z) i‖≤B ∧
        ‖(ginibreFramePhysicalPrefix (x n z) i)⁻¹‖≤B :=
      max_le_iff.mp (le_of_not_gt fun hi ↦ h (Or.inl ⟨i,hi⟩))
    have hExp : ENNReal.ofReal (Real.exp (Q n z))<ENNReal.ofReal R :=
      lt_of_not_ge fun he ↦ h (Or.inr (show z∈G from he))
    have hQr : Q n z≤R :=
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (Q n z))).trans
        ((ENNReal.ofReal_lt_ofReal_iff hR).mp hExp).le
    have hPert : 8*B^4*s n≤1/2 := by
      have hs' := (le_div_iff₀ (show 0<16*B^4 by positivity)).mp
        (hsₙ.trans (min_le_right _ _))
      nlinarith only [hs']
    have hFrob (T : M) (hT : entryNorm T≤V+1) : ginibreComplexFrobeniusSq T≤(k+1:ℝ)^2*(V+1)^2 := by
      unfold ginibreComplexFrobeniusSq
      calc
        _ ≤ ∑ _ : F,∑ _ : F,(V+1)^2 := Finset.sum_le_sum fun i _ ↦
          Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _)
            ((Matrix.norm_entry_le_entrywise_sup_norm T).trans hT) 2
        _ = _ := by simp only [Finset.sum_const,Fintype.card_fin,Finset.card_univ,nsmul_eq_mul,
          Nat.cast_add,Nat.cast_one]; ring
    have hW' : 0<(W n:ℝ) := by exact_mod_cast hW n
    have ha : ‖a n‖≤1 := le_of_sq_le_sq (by linarith only [hBulk n,hδ]) zero_le_one
    have hBounds (T : M) (hT : entryNorm T≤V+1) (_ : T.trace=0) :
        crossoverSourcePositiveFiniteCost (W n) T (x n z)≤P := by
      refine (crossoverSourcePositiveFiniteCost_le_of_small_steps hW' (x n z) (by omega)
        hB.le (hs₀ n) hFrame hStep (hsₙ.trans ((min_le_left _ _).trans (by norm_num))) hPert T).trans ?_
      exact (mul_le_mul_of_nonneg_left (hFrob T hT) (by positivity)).trans_eq (by unfold P; ring)
    have hΔ := hDiff hW' (a n) ha (x n z) (fun i ↦ (hStep i).trans (hsₙ.trans (min_le_left _ _)))
      hP hBounds D₀ (D n) le_rfl hDnear hD₀ (hDt n)
    have hRate : 3*entryNorm (D n-D₀)*(P+C*Real.sqrt P*Real.sqrt (Q n z))≤
        K₀*entryNorm (D n-D₀) := by
      unfold K₀
      calc
        _ ≤ 3*entryNorm (D n-D₀)*(P+C*Real.sqrt P*Real.sqrt R) := by
          gcongr
        _ = _ := by ring
    exact (not_lt_of_ge (hΔ.trans (hRate.trans hNear))) hFar
  · exact (add_le_add hBtail hG).trans (by
      rw [← ENNReal.ofReal_add (half_pos hp₀).le (half_pos hp₀).le,add_halves]
      exact hpη.le)

set_option maxHeartbeats 7500000 in
theorem exists_tendsto_measure_crossoverBulkClippedPositiveSource_moving
    (a : ℕ→ℂ) {q₀ δ τ : ℝ} (hq₀ : 0≤q₀) (hδ : 0<δ) (hδ₁ : δ≤1)
    (hBulk : ∀ n,‖a n‖^2≤1-δ) (hQ : Tendsto (fun n ↦ ‖a n‖^2) atTop (𝓝 q₀))
    (l W : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hW : ∀ n,0<W n)
    (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop) (hτ : 0<τ)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ))
    (hK : ∀ n,(ginibreCyclicComplexRowCovariance (l n) (‖a n‖^2) (W n:ℝ)).PosDef)
    (D : ℕ→M) (D₀ : M) (hD : Tendsto D atTop (𝓝 D₀))
    (hDt : ∀ n,(D n).trace=0) (hD₀ : D₀.trace=0)
    (s : ℕ→ℝ) (hs₀ : ∀ n,0≤s n) (hs : Tendsto s atTop (𝓝 0)) :
    let q n := ‖a n‖^2
    let x n := (ginibreFrameQuadraticReadoutEquiv (k+1) (l n)).symm
    ∃ ε₀>0,∀ ε>0,ε≤ε₀ →
      let κ n := (ginibreFrameHierarchicalLaw (l n) (q n) (W n) (hK n) (k+1)).withDensity
        (crossoverBulkPositiveClippedReferenceDensity ε (q n) (W n))
      ∀ e>0,Tendsto (fun n ↦ κ n {z : X[l n] |
        (∀ i,ginibreFrameCoordinateSize (ginibreFrameClosedTangentField (x n z) i)≤s n) ∧
        e < |crossoverSourcePositiveShiftedExponent (W n) (a n) (D n) (x n z)-
          crossoverSourcePositiveShiftedExponent (W n) (a n) D₀ (x n z)| }) atTop (𝓝 0) := by
  intro q x
  obtain ⟨ε₀,hε₀,h⟩ := exists_tendsto_measure_crossoverBulkClippedPositiveSource_moving_all_sources
    a hq₀ hδ hδ₁ hBulk hQ l W hl hW hWide hτ hRatio hK s hs₀ hs
  exact ⟨ε₀,hε₀,fun ε hε hε' ↦ h ε hε hε' D D₀ hD hDt hD₀⟩

end NHBandPoisson
