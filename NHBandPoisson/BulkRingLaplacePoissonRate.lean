module

public import NHBandPoisson.BulkRingDiskPoissonRate
public import NHBandPoisson.RingLaplacePoissonError

/-! A quantitative form of the periodic Laplace limit for Lipschitz
tests. Averaging over disks of radius 1/N controls the comparison
between the ring and the independent paths. -/

@[expose] public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal BigOperators

namespace NHBandPoisson

/-- A finite-size bound uniformly over bulk centers and nonnegative
Lipschitz tests supported in the observation disk. -/
def BulkRingLaplacePoissonRate : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 →
    ∃ c>0,∃ C≥0,∃ D≥0,∃ A>0,∃ α>0,∃ a>0,∃ b>0,∃ M : ℕ,
      ∀ W L : ℕ,0<W → 6≤L →
      let N : ℝ := ((W*L:ℕ):ℝ)
      let k := poissonPathBlocks (W*L)
      let h := poissonCollarBlocks a W (W*L)
      let q := (W:ℝ)*(k:ℝ)/N
      2*h+2*h<L → 2*h≤k → k≤L → M≤2*h →
      ∀ {R : ℝ},0<R → (R+1)*Real.sqrt (q/c)≤δ/16 →
      let area := Real.pi*R^2/c
      let χ := Real.sqrt ((R/Real.sqrt c)*(Real.sqrt (2*q)*Real.log (2*N)))
      let η := (A*(W:ℝ)^636*(Real.exp (-α*(L:ℝ)/W)+2*Real.exp (-α*(k:ℝ)/W))+
        (992*Real.exp 24/3)*C*(8/δ)*((R+1)*Real.sqrt (q/c)))/c
      let m := (1+η+C/c)*Real.pi*(R+1)^2
      ∀ z∈bulk δ,∀ {f : ℂ→ℝ} {K : ℝ≥0},
        LipschitzWith K f → HasCompactSupport f → (∀ w,0≤f w) → (∀ w,f w≠0→‖w‖<R) →
        let Λ := ∫ w,1-Real.exp (-f w)
        |ringSpectralLaplace bulkMeanDensityLimit W L z f-unitPlanarPoissonLaplace f|≤
          2*(K:ℝ)*m/N+((∫ w,f w)+Λ)*((8*C/c)*((h:ℝ)/(k:ℝ))+b/(Real.pi*N))+
          2*(C*area)^2*q+D*area*χ+η*Λ

set_option maxHeartbeats 1900000 in
theorem bulkRingLaplacePoissonRate_of_bulkLower
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z) :
    BulkRingLaplacePoissonRate := by
  intro δ hδ hδ'
  obtain ⟨c,hc,hLower⟩ := hLower δ hδ hδ'
  obtain ⟨C,hC,B,hB,D,hD,M₀,hUpper,hOpen,hHits⟩ := exists_poissonDensityAndMultipleHitEstimates hδ hδ'
  obtain ⟨A,hA,α,hα,hDensity⟩ := exists_unfoldedRingDensity_rate_of_reference hδ hδ' hc hC
  obtain ⟨a₀,ha₀,b,hb,hCut⟩ := exists_unfoldedDisk_cut_comparison_length
    (D:=3) (R₀:=1) hδ hδ'.le (by norm_num) zero_lt_one hc hC
  let a := max a₀ B
  let M := max M₀ 6
  refine ⟨c,hc,C,hC,D,hD,A,hA,α,hα,a,ha₀.trans_le (le_max_left _ _),b,hb,M,?_⟩
  intro W L hW hL N k h q hhL hhk hkL hM R hR hSmall area χ η m z hz f K hf hfCpt hf₀ hSupp Λ
  let T := R+1
  let r := N⁻¹
  let s := Real.sqrt (N*bulkMeanDensityLimit W z)
  have hL₀ : 0<L := (by decide : 0<6).trans_le hL
  have hh : 0<h := poissonCollarBlocks_pos a W (W*L)
  have hk : 0<k := (by omega : 0<2*h).trans_le hhk
  have hM₀ : M₀≤2*h := (le_max_left _ _).trans hM
  have hk₆ : 6≤k := ((le_max_right M₀ 6).trans hM).trans hhk
  have hN₀ : 0<N := by
    change (0:ℝ)<((W*L:ℕ):ℝ)
    exact_mod_cast Nat.mul_pos hW hL₀
  have hN₁ : 1≤N := by
    change (1:ℝ)≤((W*L:ℕ):ℝ)
    exact_mod_cast Nat.succ_le_iff.mpr (Nat.mul_pos hW hL₀)
  have hr : 0<r := inv_pos.mpr hN₀
  have hr₁ : r≤1 := inv_le_one_of_one_le₀ hN₁
  have hT₀ : 0<T := by unfold T; positivity
  have hlog : a*(W:ℝ)*Real.log N≤((h-1:ℕ):ℝ) := poissonCollarBlocks_log_le a W (W*L)
  have hCoeff : 0≤(W:ℝ)*Real.log N := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hN₁)
  have hlog₀ : a₀*(W:ℝ)*Real.log ((L*W:ℕ):ℝ)≤((h-1:ℕ):ℝ) := by
    rw [Nat.mul_comm L W,mul_assoc]
    exact (mul_le_mul_of_nonneg_right (le_max_left a₀ B) hCoeff).trans (by simpa only [mul_assoc] using hlog)
  have hlogW : Real.log (2*(W:ℝ))≤Real.log N := by
    apply Real.log_le_log (by positivity)
    change (2*(W:ℝ))≤((W*L:ℕ):ℝ)
    rw [Nat.cast_mul,mul_comm 2]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast ((by decide : 2≤6).trans hL)) (Nat.cast_nonneg _)
  have hRef : B*(W:ℝ)*Real.log (2*(W:ℝ))≤(k:ℝ) := by
    calc
      _≤B*(W:ℝ)*Real.log N := mul_le_mul_of_nonneg_left hlogW (by positivity)
      _≤a*(W:ℝ)*Real.log N := by
        rw [mul_assoc B,mul_assoc a]
        exact mul_le_mul_of_nonneg_right (le_max_right a₀ B) hCoeff
      _≤(h-1:ℕ) := hlog
      _≤(k:ℝ) := by exact_mod_cast (show h-1≤k by omega)
  have hν : c≤bulkMeanDensityLimit W z := hLower W (Nat.succ_le_iff.mpr hW) z hz
  have hν₀ := hc.trans_le hν
  have hs : 0<s := Real.sqrt_pos_of_pos (mul_pos hN₀ hν₀)
  have hsN : c*N≤s^2 := by
    have he : s^2=N*bulkMeanDensityLimit W z := Real.sq_sqrt (mul_nonneg hN₀.le hν₀.le)
    rw [he,mul_comm c]
    exact mul_le_mul_of_nonneg_left hν hN₀.le
  have hRoot : 1≤Real.sqrt ((W*k:ℕ):ℝ) := Real.one_le_sqrt.mpr (by
    exact_mod_cast Nat.succ_le_iff.mpr (Nat.mul_pos hW hk))
  have hRatio : T/s≤δ/16 := by
    calc
      _≤T*(Real.sqrt ((W*k:ℕ):ℝ)/s) := by
        rw [div_eq_mul_inv,div_eq_mul_inv (Real.sqrt _)]
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (inv_nonneg.mpr hs.le) hRoot) hT₀.le
      _≤T*Real.sqrt (q/c) := mul_le_mul_of_nonneg_left
        (sqrt_referenceSize_div_unfoldingScale_le hW hL₀ k hc hν) hT₀.le
      _≤_ := hSmall
  obtain ⟨P,hP,hSizes,_⟩ := OpenPathPartition.exists_lengthControlledPartition hk hkL
  have hρ : ∀ v∈closedBall (0:ℂ) T,|unfoldedRingDensity W L z v-1|≤η :=
    hDensity W L k hW hL hk₆ (hUpper W k hW hk₆ hRef) z hz hν T hT₀.le hSmall
  have hGeo : (‖(0:ℂ)‖+T)/s≤δ/8 := by
    simp only [norm_zero,zero_add]
    linarith
  have hBallT : closedBall z (T/s)⊆bulk (δ/2) := by
    simpa only [zero_div,add_zero] using unfolded_closedBall_subset_bulk hδ hδ'.le hs hz hGeo
  have hBall : ball z (R/s)⊆bulk (δ/2) :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall
      (div_le_div_of_nonneg_right (by unfold T; linarith) hs.le))).trans hBallT
  have hΔ : s^2≥c*((L*W:ℕ):ℝ) := by rwa [Nat.mul_comm L W]
  let X (P' : BandMatrix W L) := fun j ↦ (s:ℂ)*(orderedEigenvalues P' j-z)
  let Y (P' : BandMatrix W L) := P.unfoldedRingLeafEigenvalues s z P'
  let Δ := (8*C*Real.pi*r^2/c)*((h:ℝ)/(k:ℝ))+b*N^(-(3:ℝ))
  have hDiff (w : ℂ) (hw : ‖w‖≤R) :
      (∫ P',|configurationDiskCount (X P') w r-configurationDiskCount (Y P') w r| ∂matrixLaw W L)≤Δ := by
    have hRad : r/s≤1 := by
      have he := (div_le_div_of_nonneg_right (hr₁.trans (by unfold T; linarith)) hs.le).trans hRatio
      linarith
    have hBulk : (‖w‖+r)/s≤δ/8 := by
      have he := (div_le_div_of_nonneg_right (add_le_add hw hr₁) hs.le).trans hRatio
      linarith
    have he := hCut P ((by decide : 3≤6).trans hL) hW hk hh hhL hP hhk hlog₀ hs hΔ hz
      w r hr.le hRad hBulk (hOpen _ _ hW (by omega)) (hOpen _ _ hW hM₀)
    rwa [Nat.mul_comm L W] at he
  have hVol : volume.real (ball (0:ℂ) T)=Real.pi*T^2 := by
    rw [Measure.real,Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hT₀.le,ENNReal.coe_toReal,NNReal.coe_real_pi,mul_comm]
  have hMassX : (∫ P',configurationDiskCount (X P') 0 T ∂matrixLaw W L)≤(1+η)*Real.pi*T^2 := by
    have he := abs_integral_unfoldedRingWindowCount_sub_area_le hW hL₀ z hν₀ measurableSet_ball
      (ball_subset_closedBall : ball (0:ℂ) T⊆closedBall 0 T) (fun w hw ↦ hρ w (ball_subset_closedBall hw))
    simp_rw [scaledBandWindowCount_cast_eq_sum,hVol] at he
    change |(∫ P',configurationDiskCount (X P') 0 T ∂matrixLaw W L)-Real.pi*T^2|≤η*(Real.pi*T^2) at he
    nlinarith only [(le_abs_self _).trans he]
  have hDen (l : P.Leaf) (w : ℂ) (hw : w∈ball (z+(0:ℂ)/(s:ℂ)) (T/s)) :
      finiteOpenDensity W (P.leafLength l) w≤ENNReal.ofReal C :=
    hOpen W _ hW ((hM₀.trans hhk).trans (P.leafLength_ge_of_minimumLength hP l)) w
      (hBallT (ball_subset_closedBall (by simpa only [zero_div,add_zero] using hw)))
  have hMassY : (∫ P',configurationDiskCount (Y P') 0 T ∂matrixLaw W L)≤(C/c)*Real.pi*T^2 := by
    have he := P.integral_unfoldedRingLeafDiskCount_le_density
      (P.minimumLength_mono (Nat.succ_le_iff.mpr hk) hP) hW hs hC z 0 hT₀.le hDen
    have hRadius : (T/s)^2≤T^2/(c*N) := by
      rw [div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hc hN₀) hsN
    change (∫ P',configurationDiskCount (Y P') 0 T ∂matrixLaw W L)≤N*C*(Real.pi*(T/s)^2) at he
    calc
      _≤_ := he
      _≤N*C*(Real.pi*(T^2/(c*N))) := by gcongr
      _=_ := by field_simp [hc.ne',hN₀.ne']
  have hMass : (∫ P',configurationDiskCount (X P') 0 (R+r)+configurationDiskCount (Y P') 0 (R+r)
      ∂matrixLaw W L)≤m := by
    let μ := matrixLaw W L
    have hX : Measurable X := measurable_unfoldedRingEigenvalues s z
    have hY : Measurable Y := P.measurable_unfoldedRingLeafEigenvalues s z
    have hMono := integral_mono
      ((integrable_configurationDiskCount μ hX 0 (R+r)).add (integrable_configurationDiskCount μ hY 0 (R+r)))
      ((integrable_configurationDiskCount μ hX 0 T).add (integrable_configurationDiskCount μ hY 0 T))
      (fun P' ↦ add_le_add (configurationDiskCount_mono_radius (X P') 0 (add_le_add le_rfl hr₁))
        (configurationDiskCount_mono_radius (Y P') 0 (add_le_add le_rfl hr₁)))
    refine hMono.trans ?_
    change (∫ P',configurationDiskCount (X P') 0 T+configurationDiskCount (Y P') 0 T ∂μ)≤m
    rw [integral_add (integrable_configurationDiskCount μ hX 0 T) (integrable_configurationDiskCount μ hY 0 T)]
    exact (add_le_add hMassX hMassY).trans_eq (by unfold m T; ring)
  have he := abs_ringSpectralLaplace_sub_poisson_le_of_diskComparison hc hC hD hOpen hHits hW hL₀ P
    (hM₀.trans hhk) hk hP (fun l ↦ (hSizes l).le) z hν hf hfCpt hf₀ hR hr hSupp
    (fun w hw ↦ hρ w (closedBall_subset_closedBall (by unfold T; linarith) (ball_subset_closedBall hw)))
    hBall hMass hDiff
  have hΔe : (Real.pi*r^2)⁻¹*Δ=(8*C/c)*((h:ℝ)/(k:ℝ))+b/(Real.pi*N) := by
    unfold Δ r
    rw [Real.rpow_neg hN₀.le,Real.rpow_ofNat]
    field_simp [Real.pi_ne_zero,hc.ne',hN₀.ne']
  rw [← mul_assoc (2:ℝ) (K:ℝ) r] at he
  change |ringSpectralLaplace bulkMeanDensityLimit W L z f-unitPlanarPoissonLaplace f|≤
    2*(K:ℝ)*r*m+(Real.pi*r^2)⁻¹*(((∫ w,f w)+Λ)*Δ)+2*(C*area)^2*q+D*area*χ+η*Λ at he
  refine he.trans_eq ?_
  rw [show (Real.pi*r^2)⁻¹*(((∫ w,f w)+Λ)*Δ)=
    ((∫ w,f w)+Λ)*((Real.pi*r^2)⁻¹*Δ) by ring,hΔe]
  unfold r
  ring

end NHBandPoisson
