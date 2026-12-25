module

public import CrossoverCenterIntensityCalibration
public import NHBandPoisson.CrossoverCenterPalmLogTest
public import NHBandPoisson.CrossoverPalmPairWindowTest

/-! Averaging the finite reduced Palm Jensen estimate over pins in the
microscopic unit disk gives the bound for the limiting center pair law. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Metric Set Function
open scoped ENNReal Topology

namespace NHBandPoisson

set_option maxHeartbeats 8500000 in
theorem lintegral_crossoverBulkPalmLogTest_le
    (l k : ℕ) (hl : 3≤l+1) (hk : schurFlagRegularityMinWidth 1≤1+k)
    (b : ℂ) {R C : ℝ}
    (hPos : ∀ a∈crossoverBulkMicroscopicDisk l k b 1,0<crossoverRankOneSpectralDensity l k a)
    (hJensen : ∀ a∈crossoverBulkMicroscopicDisk l k b 1,
      let d := crossoverRankOneRingLayout l k
      let q := schurFlagRingPivots d (by omega : 1≤1+k)
      let ε := ((Real.sqrt (((k+1)*(l+1):ℕ):ℝ))⁻¹:ℝ)
      let g p := crossoverLogarithmicSpectrumCount R
        ((ε:ℂ)⁻¹ • (crossoverRankOnePinnedComplement d q a p-a • 1))
      Integrable g (crossoverRankOneComplementPalmMeasure d q a) ∧
        (∫ p,g p ∂crossoverRankOneComplementPalmMeasure d q a)≤C) :
    (∫⁻ x,ENNReal.ofReal (crossoverCenterPalmLogTest R x) ∂bandSpectralFactorialIntensity (matrixLaw (1+k) (l+1)) 2 (Real.sqrt ((l+1:ℝ)*(1+k:ℕ))) b) ≤
      ENNReal.ofReal C*(expectedSpectrum (matrixLaw (1+k) (l+1))) (crossoverBulkMicroscopicDisk l k b 1) := by
  classical
  let N := crossoverRankOneRingSize l k
  let s := Real.sqrt ((l+1:ℝ)*(1+k:ℕ))
  let ε := ((Real.sqrt (((k+1)*(l+1):ℕ):ℝ))⁻¹:ℝ)
  let D := crossoverBulkMicroscopicDisk l k b 1
  let d := crossoverRankOneRingLayout l k
  let q := schurFlagRingPivots d (by omega : 1≤1+k)
  let ρ (a : ℂ) := crossoverRankOneSpectralDensity l k a
  let I (a : ℂ) := crossoverRankOnePinTestIntensity d q a a
  let P a := crossoverRankOneComplementPalmMeasure d q a
  let G (p : ℂ × ℂ) : ℝ≥0∞ :=
    if p.1∈D then ENNReal.ofReal (2*logarithmicDiskWeight R ((s:ℂ)*(p.2-p.1))) else 0
  let g (p : ℂ × ℂ) : ℝ≥0∞ := ENNReal.ofReal (crossoverCenterPalmLogTest R ![p.1,p.2])
  have hD : MeasurableSet D := measurableSet_closedBall
  have hS : 0<s := Real.sqrt_pos.mpr (by positivity)
  have hε : ε=s⁻¹ := by
    unfold ε s
    congr 2
    push_cast
    ring
  have hε₀ : (ε:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (hε.symm ▸ (inv_ne_zero hS.ne'))
  have hεS : (ε:ℂ)⁻¹=(s:ℂ) := by rw [hε,Complex.ofReal_inv,inv_inv]
  have hNear (a : ℂ) : a∈D ↔ (s:ℂ)*(a-b)∈closedBall 0 1 := by
    have he := crossoverBulkDisk_preimage l k b 1
    change (fun z : ℂ ↦ (s:ℂ)*(z-b)) ⁻¹' closedBall 0 1=D at he
    rw [← he]
    rfl
  have hDiag (a : ℂ) : G (a,a)=0 := by simp [G,logarithmicDiskWeight]
  have hgDiag (a : ℂ) : g (a,a)=0 := by simp [g,crossoverCenterPalmLogTest,logarithmicDiskWeight]
  have hG : Measurable G := by
    unfold G
    apply Measurable.ite (measurable_fst hD) _ measurable_const
    exact (measurable_const.mul ((measurable_logarithmicDiskWeight R).comp
      ((measurable_snd.sub measurable_fst).const_mul (s:ℂ)))).ennreal_ofReal
  have hg : Measurable g := by
    apply (measurable_crossoverCenterPalmLogTest R).ennreal_ofReal.comp
    exact measurable_pi_iff.2 (fun i ↦ by fin_cases i <;> simp <;> fun_prop)
  have hRel (a z : ℂ) : g ((s:ℂ)*(a-b),(s:ℂ)*(z-b))=G (a,z) := by
    have he : (s:ℂ)*(z-b)-(s:ℂ)*(a-b)=(s:ℂ)*(z-a) := by ring
    by_cases ha : a∈D
    · have ha' := (hNear a).1 ha
      simp [g,G,ha,crossoverCenterPalmLogTest,ha',he]
    · have ha' : (s:ℂ)*(a-b)∉closedBall 0 1 := fun hz ↦ ha ((hNear a).2 hz)
      simp [g,G,ha,crossoverCenterPalmLogTest,ha']
  have hI (a : ℂ) : (I a).toReal=ρ a := toReal_crossoverRankOnePinTestIntensity_self l k a
  have hFin (a : ℂ) (ha : a∈D) : I a≠0 ∧ I a≠⊤ := by
    have hp : 0<(I a).toReal := (hI a).symm ▸ hPos a ha
    have hh := ENNReal.toReal_pos_iff.mp hp
    exact ⟨hh.1.ne',hh.2.ne⟩
  have hSize : (l+1)*(1+k)=(N-1)+1 :=
    (Nat.sub_add_cancel (Nat.succ_le_of_lt (crossoverRankOneRingSize_pos l k))).symm
  have hRank : 1+(N-1)=(N-1)+1 := Nat.add_comm _ _
  have hPair := lintegral_crossoverRankOneReducedPalmCount_eq_intensity hSize hRank G hG hDiag
  have hPair' := hPair (fun a ↦ by
    by_cases ha : a∈D
    · exact Or.inl (hFin a ha)
    · exact Or.inr (fun z ↦ ite_eq_right ha))
  have hTest := lintegral_bandSpectralFactorialIntensity_pair_of_zero_diagonal
    (matrixLaw (1+k) (l+1)) s b hg hgDiag
  change (∫⁻ x,g (x 0,x 1) ∂bandSpectralFactorialIntensity (matrixLaw (1+k) (l+1)) 2 (Real.sqrt ((l+1:ℝ)*(1+k:ℕ))) b)=_ at hTest
  have hv (x : Fin 2→ℂ) : g (x 0,x 1)=ENNReal.ofReal (crossoverCenterPalmLogTest R x) := by
    unfold g
    congr 2
    funext i
    fin_cases i <;> simp
  simp_rw [hv,hRel] at hTest
  rw [hTest,hPair']
  change (∫⁻ a : ℂ,I a*∫⁻ p,∑ j,
        G (a,orderedEigenvalues (crossoverRankOnePinnedComplement d q a p) j) ∂P a)≤_
  calc
    _ ≤ ∫⁻ a : ℂ,D.indicator (fun a ↦ ENNReal.ofReal (ρ a)*ENNReal.ofReal C) a := by
      apply lintegral_mono
      intro a
      by_cases ha : a∈D
      · rw [indicator_of_mem ha,← hI a,ENNReal.ofReal_toReal (hFin a ha).2]
        apply mul_le_mul' le_rfl
        obtain ⟨hInt,hBound⟩ := hJensen a ha
        let f (p : _) := crossoverLogarithmicSpectrumCount R
          ((ε:ℂ)⁻¹ • (crossoverRankOnePinnedComplement d q a p-a • 1))
        have hNN (p : _) : 0≤f p := crossoverLogarithmicSpectrumCount_nonneg _ _
        have hF : (∫⁻ p,∑ j,G (a,orderedEigenvalues (crossoverRankOnePinnedComplement d q a p) j) ∂P a)=
            ∫⁻ p,ENNReal.ofReal (f p) ∂P a := by
          apply lintegral_congr
          intro p
          rw [show f p=2*∑ j,logarithmicDiskWeight R
              ((s:ℂ)*(orderedEigenvalues (crossoverRankOnePinnedComplement d q a p) j-a)) by
            unfold f
            rw [crossoverLogarithmicSpectrumCount_shift_scale R _ a hε₀,hεS],Finset.mul_sum,
            ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ mul_nonneg (by norm_num) (logarithmicDiskWeight_nonneg R _))]
          simp [G,ha]
        rw [hF,← ofReal_integral_eq_lintegral_ofReal hInt (.of_forall hNN)]
        exact ENNReal.ofReal_le_ofReal hBound
      · simp [G,ha]
    _ = _ := by
      rw [lintegral_indicator hD,mul_comm (ENNReal.ofReal C),
        expectedSpectrum_crossoverRankOne_eq_withDensity l k hl hk,withDensity_apply _ hD]
      have hρ : Measurable ρ := (continuous_crossoverRankOneSpectralDensity l k hl hk).measurable
      rw [lintegral_mul_const'' _ hρ.ennreal_ofReal.aemeasurable]

set_option maxHeartbeats 8500000 in
theorem exists_crossoverBulk_logarithmicPairBound
    {τ : ℝ} (hτ : 0<τ)
    (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1)
    (hA : Tendsto (fun n ↦ (l n+1:ℝ)/(((1+k n:ℕ):ℝ))) atTop (𝓝 τ))
    (b : ℕ→ℂ) (b₀ : ℂ) (hb₀ : ‖b₀‖<1) (hb : Tendsto b atTop (𝓝 b₀))
    (E : ℝ→ℝ)
    (hLimit : ∀ R>0,Tendsto (fun n ↦ ∫⁻ x,ENNReal.ofReal (crossoverCenterPalmLogTest R x)
      ∂bandSpectralFactorialIntensity (matrixLaw (1+k n) (l n+1)) 2
        (Real.sqrt ((l n+1:ℝ)*(1+k n:ℕ))) (b n)) atTop (𝓝 (ENNReal.ofReal (E R)))) :
    ∃ B D : ℝ,∀ R>0,E R≤R^2+B*R+D := by
  let N (n : ℕ) := (l n+1:ℝ)*(1+k n:ℕ)
  let η n := (Real.sqrt (N n))⁻¹
  let D n := crossoverBulkMicroscopicDisk (l n) (k n) (b n) 1
  have hη (n : ℕ) : 0≤η n := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hN : Tendsto N atTop atTop := by
    apply tendsto_atTop_mono (f:=fun n ↦ (k n:ℝ)) _ (tendsto_natCast_atTop_atTop.comp hk)
    intro n
    unfold N
    simp only [Nat.cast_add,Nat.cast_one]
    nlinarith [Nat.cast_nonneg (α:=ℝ) (k n),Nat.cast_nonneg (α:=ℝ) (l n)]
  have hη₀ : Tendsto η atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hN)
  have hD (n : ℕ) : D n=closedBall (b n) (η n) := by
    unfold D crossoverBulkMicroscopicDisk η N
    push_cast
    rw [one_mul,add_comm (k n:ℝ)]
  have hAspect : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/((k n+1:ℕ):ℝ)) atTop (𝓝 τ) := by
    simpa only [Nat.cast_add,Nat.cast_one,add_comm] using hA
  have hShrink (P : ℕ→ℂ→Prop) (hP : ∀ a : ℕ→ℂ,Tendsto a atTop (𝓝 b₀) → ∀ᶠ n in atTop,P n (a n)) :
      ∀ᶠ n in atTop,∀ a∈D n,P n a := by
    have h := eventually_forall_closedBall_of_moving_center (0:ℂ) η hη hη₀
      (fun n z ↦ P n (b n+z)) (fun a ha ↦ by
        apply hP
        simpa only [add_zero] using hb.add ha)
    filter_upwards [h] with n hn a ha
    have hz : a-b n∈closedBall (0:ℂ) (η n) := by
      rw [hD,mem_closedBall,dist_eq_norm] at ha
      simpa only [mem_closedBall,dist_zero_right] using ha
    have hE : b n+(a-b n)=a := by abel
    simpa only [hE] using hn (a-b n) hz
  have hPos : ∀ᶠ n in atTop,∀ a∈D n,0<crossoverRankOneSpectralDensity (l n) (k n) a := by
    apply hShrink
    intro a ha
    have h := tendsto_crossoverRankOneSpectralDensity hτ l k hl hk hLen hAspect
      a b₀ hb₀ ha
    filter_upwards [h.eventually_const_lt (inv_pos.mpr Real.pi_pos)] with n hn
    exact (div_pos_iff_of_pos_right (Nat.cast_pos.mpr (crossoverRankOneRingSize_pos _ _))).mp hn
  let δ := (1-‖b₀‖^2)/2
  have hNorm : ‖b₀‖^2<1 := by nlinarith [norm_nonneg b₀]
  have hδ : 0<δ := half_pos (sub_pos.mpr hNorm)
  have hδ₁ : δ≤1 := by unfold δ; nlinarith [sq_nonneg ‖b₀‖]
  have hBulk : δ<1-‖b₀‖^2 := half_lt_self (sub_pos.mpr hNorm)
  obtain ⟨A,B,_,_,H⟩ := exists_eventually_integrable_and_crossoverRankOnePalm_logarithmicCount_le
    (T:=τ+1) hδ hδ₁ (by positivity)
  refine ⟨B,Real.log A,?_⟩
  intro R hR
  let C := R^2+B*R+Real.log A
  let J (n : ℕ) (a : ℂ) : Prop :=
    let d := crossoverRankOneRingLayout (l n) (k n)
    let q := schurFlagRingPivots d (by omega : 1≤1+k n)
    let ε := ((Real.sqrt (((k n+1)*(l n+1):ℕ):ℝ))⁻¹:ℝ)
    let g p := crossoverLogarithmicSpectrumCount R
      ((ε:ℂ)⁻¹ • (crossoverRankOnePinnedComplement d q a p-a • 1))
    Integrable g (crossoverRankOneComplementPalmMeasure d q a) ∧
      (∫ p,g p ∂crossoverRankOneComplementPalmMeasure d q a)≤C
  have hJ : ∀ᶠ n in atTop,∀ a∈D n,J n a := hShrink J (fun a ha ↦
    H hτ (lt_add_one τ) l k hl hk hLen hAspect a b₀ ha hBulk R hR)
  have hC : 0≤C := by
    obtain ⟨n,hn⟩ := hJ.exists
    have hz : b n∈D n := by rw [hD,mem_closedBall,dist_self]; exact hη n
    exact (integral_nonneg fun _ ↦ crossoverLogarithmicSpectrumCount_nonneg _ _).trans (hn (b n) hz).2
  have hReg : ∀ᶠ n in atTop,schurFlagRegularityMinWidth 1≤1+k n :=
    (hk.eventually_ge_atTop _).mono fun n hn ↦ hn.trans (Nat.le_add_left _ _)
  have hFin : ∀ᶠ n in atTop,
      (∫⁻ x,ENNReal.ofReal (crossoverCenterPalmLogTest R x)
        ∂bandSpectralFactorialIntensity (matrixLaw (1+k n) (l n+1)) 2 (Real.sqrt (N n)) (b n))≤
        ENNReal.ofReal C*(expectedSpectrum (matrixLaw (1+k n) (l n+1))) (D n) := by
    filter_upwards [hPos,hJ,hReg] with n hp hj hW
    exact lintegral_crossoverBulkPalmLogTest_le (l n) (k n) (hLen n) hW (b n) hp hj
  let M n := expectedSpectrum (matrixLaw (1+k n) (l n+1))
  have hMass : Tendsto (fun n ↦ (M n).real (D n)) atTop (𝓝 (1:ℝ)) := by
    simpa only [one_pow] using
      tendsto_crossoverBulkExpectedDiskCount hτ zero_lt_one l k hl hk hLen hA b b₀ hb₀ hb
  have hUp : Tendsto (fun n ↦ ENNReal.ofReal C*M n (D n)) atTop (𝓝 (ENNReal.ofReal C)) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hMass.const_mul C)
    rw [mul_one] at h
    refine h.congr fun n ↦ ?_
    change ENNReal.ofReal (C*(M n).real (D n))=_
    rw [ENNReal.ofReal_mul hC,Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp (le_of_tendsto_of_tendsto
    (hLimit R hR) hUp hFin)

theorem exists_crossoverCenterReducedPalm_jensenBound {τ : ℝ} (hτ : 0<τ) :
    ∃ B D : ℝ,∀ R>0,
      2*(∫ z,logarithmicDiskWeight R z*crossoverCenterReducedPalmDensity hτ z)≤R^2+B*R+D := by
  obtain ⟨l,hl,hLen,hA⟩ := exists_crossoverCenterIntensitySchedule hτ
  exact exists_crossoverBulk_logarithmicPairBound hτ l id hl tendsto_id hLen hA
    (fun _ ↦ 0) 0 (by simp) tendsto_const_nhds _
    (fun R hR ↦ tendsto_lintegral_crossoverCenterPalmLogTest l id hl tendsto_id hτ hR hA)

end NHBandPoisson
