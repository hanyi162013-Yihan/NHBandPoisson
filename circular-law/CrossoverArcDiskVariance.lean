module

public import CrossoverArcScaledRootMass

/-! One-disk spectral averaging for the actual spatial pencil. This
version uses a uniform bound on the diagonal of the smoothed kernel. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson

/-- The normalized empirical count in any translated unit disk has a
second moment about one bounded by the logarithmic pair error, the
boundary collar, and the atom mass times the smoothing diagonal. -/
theorem eventually_integral_crossoverArcScaledDiskMassSquared_sub_one_le
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    (d : unitInterval) (hd : 0<(d:ℝ)) (a : ∀ n,Fin (l n+1)→ℂ) {B m r δ : ℝ}
    (hB : 0≤B) (ha : ∀ n i,‖a n i‖≤B) (hm : 0 < m) (hδ : 0<δ) (hsmall : 8*δ≤r)
    (hR : r+2*δ≤1) (x : ℂ) :
    ∀ η>0,∀ᶠ n in atTop,
      let D := closedBall x 1
      let s := r+4*δ
      let h := ((d:ℝ)*m^2)⁻¹
      let N (X : BandMatrix (1+k n) (l n+1)) := (crossoverRingArcScaledRootSum
        (crossoverArcDiscreteInterval (l n) d) (a n) (crossoverArcIntervalMicroscopicScale (l n) (k n) : ℂ)
        m h (D.indicator (fun _ ↦ (1:ℝ≥0∞))) X).toReal
      (∫ X,(N X-1)^2 ∂matrixLaw (1+k n) (l n+1))≤
        volume.real (closedBall x (1+(r+2*δ)))*
          ((h/δ^2+(s/r)^2*(1+Real.sqrt (3*τ/2)/(s*m))-(1-(r+2*δ))^2)/Real.pi)+η := by
  intro η hη
  let D := closedBall x 1
  let s := r+4*δ
  let h := ((d:ℝ)*m^2)⁻¹
  let V := volume.real (closedBall x (1+(r+2*δ)))
  let Q := (s/r)^2
  let R := ‖x‖+1
  let ν := crossoverUnitDiskAreaLaw x
  let K (z : ℂ) := (crossoverSmoothedLogarithmicDiskDensity r δ z).toReal
  let E := crossoverDiskKernelEnergy K ν ν
  let L := (1+Real.sqrt (3*τ/2)/(s*m))/Real.pi
  let ρ := h*(Real.pi*δ^2)⁻¹
  let β := η/(2*(V*Q+1))
  let M (n : ℕ) := BandMatrix (1+k n) (l n+1)
  let μ (n : ℕ) := matrixLaw (1+k n) (l n+1)
  let A (n : ℕ) := crossoverArcDiscreteInterval (l n) d
  let ε (n : ℕ) : ℂ := crossoverArcIntervalMicroscopicScale (l n) (k n)
  let g := D.indicator (fun _ ↦ (1:ℝ≥0∞))
  let f (z : ℂ) := ENNReal.ofReal (crossoverSmoothedLogarithmicDiskTest r δ x z)
  let N (n : ℕ) (X : M n) := (crossoverRingArcScaledRootSum (A n) (a n) (ε n) m h g X).toReal
  let C (n : ℕ) (X : M n) := (crossoverRingArcScaledRootSum (A n) (a n) (ε n) m h f X).toReal
  let P (n : ℕ) (X : M n) := (crossoverRingArcScaledLogarithmicPairSum (A n) (a n) (ε n) s m h g X).toReal
  have hr : 0<r := by linarith
  have hs : 0<s := by unfold s; positivity
  have hh : 0≤h := by unfold h; positivity
  have hR₀ : 0≤R := by unfold R; positivity
  have hV : 0≤V := ENNReal.toReal_nonneg
  have hQ : 0≤Q := sq_nonneg _
  have hβ : 0<β := div_pos hη (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (mul_nonneg hV hQ) zero_lt_one))
  have hSup (z : ℂ) (hz : ‖z‖ > R) : z∉D := by
    intro hD
    have h₁ := norm_add_le (z-x) x
    rw [sub_add_cancel] at h₁
    have h₂ := mem_closedBall.mp hD
    rw [dist_eq_norm] at h₂
    dsimp only [R] at hz
    linarith only [h₁,h₂,hz]
  have hVol : volume D=ENNReal.ofReal Real.pi := by
    unfold D
    rw [Complex.volume_closedBall]
    norm_num [← ENNReal.ofReal_coe_nnreal,NNReal.coe_real_pi]
  have hg : Measurable g := measurable_const.indicator measurableSet_closedBall
  have hgB (z : ℂ) : g z≤1 := indicator_le_self' (fun _ _ ↦ zero_le) _
  have hg₀ (z : ℂ) : g z≠⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hgB z)
  have hgSup (z : ℂ) (hz : ‖z‖ > R) : g z=0 := indicator_of_notMem (hSup z hz) _
  have hgV : (∫⁻ z,g z)=ENNReal.ofReal Real.pi := by
    rw [lintegral_indicator_const measurableSet_closedBall,one_mul]
    exact hVol
  have hNconv : Tendsto (fun n ↦ ∫ X,N n X ∂μ n) atTop (𝓝 1) := by
    have h := tendsto_integral_crossoverRingArcScaledRootSum_toReal hτ l k hl hk hLen hRatio
      d hd a hB ha hR₀ hm g hg hg₀ hgSup (hgV.trans_ne ENNReal.ofReal_ne_top)
    have hG (z : ℂ) : (g z).toReal=D.indicator (fun _ ↦ (1:ℝ)) z := by
      by_cases hz : z∈D <;> simp [g,hz]
    have hInt : (∫ z,(g z).toReal)=Real.pi := by
      simp_rw [hG]
      rw [integral_indicator measurableSet_closedBall]
      have hD : ((volume : Measure ℂ).restrict D).real univ=Real.pi := by
        rw [measureReal_def,Measure.restrict_apply_univ,hVol,ENNReal.toReal_ofReal Real.pi_pos.le]
      rw [integral_const,hD,smul_eq_mul,mul_one]
    rwa [hInt,inv_mul_cancel₀ Real.pi_pos.ne'] at h
  have hf : Measurable f := (measurable_crossoverSmoothedLogarithmicDiskTest r δ hδ x).ennreal_ofReal
  have hfB (z : ℂ) : f z≤ENNReal.ofReal Real.pi⁻¹ :=
    ENNReal.ofReal_le_ofReal (crossoverSmoothedLogarithmicDiskTest_le hr hδ x z)
  have hCconv : Tendsto (fun n ↦ ∫ X,C n X ∂μ n) atTop (𝓝 E) := by
    have h := tendsto_integral_crossoverRingArcScaledRootSum_ofReal hτ l k hl hk hLen hRatio d hd a
      hB ha hR₀ hm (crossoverSmoothedLogarithmicDiskTest r δ x)
      (measurable_crossoverSmoothedLogarithmicDiskTest r δ hδ x)
      (crossoverSmoothedLogarithmicDiskTest_nonneg r δ x) (crossoverSmoothedLogarithmicDiskTest_le hr hδ x)
      (fun z hz ↦ indicator_of_notMem (hSup z hz) _)
    rwa [integral_crossoverSmoothedLogarithmicDiskTest] at h
  have hPair := eventually_integral_crossoverRingArcScaledLogarithmicPairSum_toReal_le hτ l k hl hk hLen hRatio
    d hd a hB ha hR₀ hs hm g hg hg₀ hgSup (hgV.trans_ne ENNReal.ofReal_ne_top)
    (by rw [hgV,ENNReal.toReal_ofReal Real.pi_pos.le]; exact Real.pi_pos) β hβ
  have hgL : (1+Real.sqrt (3*τ/2)/(s*m))*(∫⁻ z,g z).toReal/Real.pi^2=L := by
    rw [hgV,ENNReal.toReal_ofReal Real.pi_pos.le]
    unfold L
    field_simp [Real.pi_pos.ne']
  have hLimit : Tendsto (fun n ↦ V*(ρ*(∫ X,N n X ∂μ n)+Q*(L+β)-2*(∫ X,C n X ∂μ n)+E))
      atTop (𝓝 (V*(ρ+Q*(L+β)-E))) := by
    have h := ((((hNconv.const_mul ρ).add_const (Q*(L+β))).sub (hCconv.const_mul 2)).add_const E).const_mul V
    convert h using 2; ring
  have hE := crossoverSmoothedLogarithmicDiskEnergy_area_ge hr hδ hR x
  have hSlack : V*Q*β<η := by
    unfold β
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity : 0<2*(V*Q+1))).mpr
    nlinarith only [mul_nonneg hV hQ,hη]
  let bound := V*((h/δ^2+Q*(1+Real.sqrt (3*τ/2)/(s*m))-(1-(r+2*δ))^2)/Real.pi)+η
  have hL : V*(ρ+Q*(L+β)-E)<bound := by
    have hExact : (h/δ^2+Q*(1+Real.sqrt (3*τ/2)/(s*m))-(1-(r+2*δ))^2)/Real.pi=
        ρ+Q*L-(1-(r+2*δ))^2/Real.pi := by
      unfold ρ L
      field_simp [Real.pi_pos.ne',hδ.ne']
    unfold bound
    rw [hExact]
    nlinarith only [mul_le_mul_of_nonneg_left hE hV,hSlack]
  filter_upwards [hPair,hLimit.eventually_lt_const hL] with n hp hn
  have hNI : Integrable (N n) (μ n) := integrable_crossoverRingArcScaledRootSum_toReal _ _ _ _ _ g hg
    ENNReal.one_ne_top hgB
  have hCI : Integrable (C n) (μ n) := integrable_crossoverRingArcScaledRootSum_toReal _ _ _ _ _ f hf
    ENNReal.ofReal_ne_top hfB
  have hPI : Integrable (P n) (μ n) := hp.1
  have hPN : (∫ X,P n X ∂μ n)≤L+β := by
    have hP := hp.2
    rw [hgL] at hP
    exact hP
  have hNbound (X : M n) : 0≤N n X ∧ N n X≤h*((1+k n)*(A n).card:ℕ) := by
    refine ⟨ENNReal.toReal_nonneg,?_⟩
    let j : ℕ := (1+k n)*(A n).card
    have hCount : crossoverRingArcRootSum (A n) (a n) (ε n) (fun p ↦ g (p.2/(m:ℂ))) X≤(j:ℝ≥0∞) := by
      have hC := crossoverRingArcRootSum_le_card_mul (A n) (a n) (ε n) (fun p ↦ g (p.2/(m:ℂ))) X
        (fun z ↦ hgB _)
      simpa only [j,Nat.cast_mul,mul_one] using hC
    have hTop : ENNReal.ofReal h*(j:ℝ≥0∞)≠⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)
    have hVal := ENNReal.toReal_mono hTop (mul_le_mul' (le_refl (ENNReal.ofReal h)) hCount)
    simpa only [N,crossoverRingArcScaledRootSum,ENNReal.toReal_mul,ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal hh,j] using hVal
  have hLhs : Integrable (fun X ↦ (N n X-1)^2) (μ n) := by
    let J := h*((1+k n)*(A n).card:ℕ)
    have hNmeas : Measurable (N n) := (measurable_crossoverRingArcScaledRootSum _ _ _ _ _ g hg).ennreal_toReal
    refine (integrable_const ((J+1)^2)).mono' ((hNmeas.sub_const 1).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun X ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hAbs : |N n X-1|≤J+1 := by
      rw [abs_le]
      constructor <;> linarith only [(hNbound X).1,(hNbound X).2]
    rw [← sq_abs (N n X-1)]
    exact pow_le_pow_left₀ (abs_nonneg _) hAbs _
  have hε : ε n≠0 := Complex.ofReal_ne_zero.mpr (by unfold crossoverArcIntervalMicroscopicScale; positivity)
  have hPoint := ae_crossoverRingArcScaledDiskMassSquared_le_energy_terms (by omega : 0<1+k n)
    (A n) (a n) hε hm hh hδ hsmall x
  change (∫ X,(N n X-1)^2 ∂μ n)≤bound
  have hRhs : Integrable (fun X ↦ V*(ρ*N n X+Q*P n X-2*C n X+E)) (μ n) :=
    ((((hNI.const_mul ρ).add (hPI.const_mul Q)).sub (hCI.const_mul 2)).add (integrable_const E)).const_mul V
  have hMono : (∫ X,(N n X-1)^2 ∂μ n)≤∫ X,V*(ρ*N n X+Q*P n X-2*C n X+E) ∂μ n := by
    refine integral_mono_ae hLhs hRhs ?_
    filter_upwards [hPoint] with X hX
    change (N n X-1)^2≤V*(h*N n X*(Real.pi*δ^2)⁻¹+Q*P n X-2*C n X+E) at hX
    have hρ : h*N n X*(Real.pi*δ^2)⁻¹=ρ*N n X := by unfold ρ; ring
    rwa [hρ] at hX
  have hInt : (∫ X,V*(ρ*N n X+Q*P n X-2*C n X+E) ∂μ n)=
      V*(ρ*(∫ X,N n X ∂μ n)+Q*(∫ X,P n X ∂μ n)-2*(∫ X,C n X ∂μ n)+E) := by
    rw [integral_const_mul]
    congr 1
    have h1 : (∫ X,ρ*N n X+Q*P n X-2*C n X+E ∂μ n)=
        (∫ X,ρ*N n X+Q*P n X-2*C n X ∂μ n)+(∫ _ : M n,E ∂μ n) :=
      integral_add (((hNI.const_mul ρ).add (hPI.const_mul Q)).sub (hCI.const_mul 2)) (integrable_const E)
    have h2 : (∫ X,ρ*N n X+Q*P n X-2*C n X ∂μ n)=
        (∫ X,ρ*N n X+Q*P n X ∂μ n)-(∫ X,2*C n X ∂μ n) :=
      integral_sub ((hNI.const_mul ρ).add (hPI.const_mul Q)) (hCI.const_mul 2)
    rw [h1,h2,integral_add (hNI.const_mul ρ) (hPI.const_mul Q)]
    have hConst : (∫ _ : M n,E ∂μ n)=E := by
      rw [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
    rw [hConst]
    simp only [integral_const_mul]
    rfl
  rw [hInt] at hMono
  refine hMono.trans ((mul_le_mul_of_nonneg_left ?_ hV).trans hn.le)
  linarith only [mul_le_mul_of_nonneg_left hPN hQ]

end NHBandPoisson
