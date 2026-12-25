module

public import NHBandPoisson.SingleCutDiskLimit
public import NHBandPoisson.PlanarRectangleLayer
public import NHBandPoisson.SmoothedSetCountComparison

/-! The comparison across a single periodic seam for prescribed
rectangles with microscopic area and bounded perimeter. -/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson

theorem integrable_eigenvalueCountIn_real {W L : ℕ}
    (μ : Measure (BandMatrix W L)) [IsFiniteMeasure μ] {S : Set ℂ} (hS : MeasurableSet S) :
    Integrable (fun A ↦ (eigenvalueCountIn A S:ℝ)) μ := by
  let f := S.indicator (fun _ : ℂ ↦ (1:ℝ))
  have h₀ (z : ℂ) : 0≤f z := by by_cases hz : z∈S <;> simp [f,hz]
  have h₁ (z : ℂ) : f z≤1 := by by_cases hz : z∈S <;> simp [f,hz]
  simp_rw [eigenvalueCountIn_cast_eq_sum]
  exact integrable_configurationTest_sum μ measurable_orderedEigenvalues (measurable_const.indicator hS) h₀ h₁

private theorem integral_eigenvalueCountIn_le_of_pointwise_density {W L : ℕ}
    (μ : Measure (BandMatrix W L)) [IsFiniteMeasure μ]
    {S : Set ℂ} (hS : MeasurableSet S) (hV : volume S≠∞)
    (d : ℂ → ℝ≥0∞) (hEq : expectedSpectrum μ S=((W*L:ℕ):ℝ≥0∞)*(∫⁻ z in S,d z))
    {C : ℝ} (hC : 0≤C) (hD : ∀ z∈S,d z≤ENNReal.ofReal C) :
    (∫ A,(eigenvalueCountIn A S:ℝ) ∂μ)≤((W*L:ℕ):ℝ)*C*(volume : Measure ℂ).real S := by
  have hPos : ∀ᵐ A ∂μ,0≤(eigenvalueCountIn A S:ℝ) :=
    Eventually.of_forall fun _ ↦ Nat.cast_nonneg _
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_eigenvalueCountIn_real μ hS) hPos,
    ← expectedSpectrum_apply_eq_expected_count μ hS,hEq,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,
    Measure.real,ENNReal.ofReal_toReal hV,mul_assoc,← setLIntegral_const]
  apply mul_le_mul_of_nonneg_left _ zero_le
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hS] with z hz
  exact hD z hz

theorem integral_cutPair_eigenvalueCountIn_le_of_density {W L : ℕ}
    (hW : 0<W) (hL : 0<L) {S : Set ℂ} (hS : MeasurableSet S) (hV : volume S≠∞)
    {C : ℝ} (hC : 0≤C)
    (hRing : ∀ z∈S,finiteRingDensity W L z≤ENNReal.ofReal C)
    (hOpen : ∀ z∈S,finiteOpenDensity W L z≤ENNReal.ofReal C) :
    (∫ A : BandMatrix W L,(eigenvalueCountIn A S:ℝ)+
      (eigenvalueCountIn (cutPeriodicWrap A) S:ℝ) ∂matrixLaw W L)≤
      2*C*((W*L:ℕ):ℝ)*(volume : Measure ℂ).real S := by
  let F (A : BandMatrix W L) : ℝ := eigenvalueCountIn A S
  let Z (A : BandMatrix W L) := cutPeriodicWrap A
  have hZ : MeasurePreserving Z (matrixLaw W L) (openMatrixLaw W L) := measurePreserving_cutPeriodicWrap W L
  have hF : Measurable F := measurable_eigenvalueCountIn_real hS
  have hR := integral_eigenvalueCountIn_le_of_pointwise_density (matrixLaw W L)
    hS hV _ (expectedSpectrum_matrixLaw_apply hW hL hS) hC hRing
  have hO := integral_eigenvalueCountIn_le_of_pointwise_density (openMatrixLaw W L)
    hS hV _ (expectedSpectrum_openMatrixLaw_apply hW hL hS) hC hOpen
  have hI : Integrable (fun A ↦ F (Z A)) (matrixLaw W L) :=
    hZ.integrable_comp_of_integrable (integrable_eigenvalueCountIn_real (openMatrixLaw W L) hS)
  have hEq : (∫ A,F (Z A) ∂matrixLaw W L)=∫ A,F A ∂openMatrixLaw W L := by
    rw [← hZ.map_eq,integral_map hZ.measurable.aemeasurable hF.aestronglyMeasurable]
  change (∫ A,F A+F (Z A) ∂matrixLaw W L)≤_
  rw [integral_add (integrable_eigenvalueCountIn_real (matrixLaw W L) hS) hI,hEq]
  exact (add_le_add hR hO).trans_eq (by ring)

theorem exists_uniform_eventually_cutPair_density_upper {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) :
    ∃ C≥0, ∀ W L : ℕ→ℕ, (∀ n,1≤W n) → (∀ n,4≤L n) →
      Tendsto (fun n ↦ W n*L n) atTop atTop → SingleCutBandwidthScale W L →
      ∀ᶠ n in atTop, ∀ z∈bulk (δ/2),
        finiteRingDensity (W n) (L n) z≤ENNReal.ofReal C ∧
          finiteOpenDensity (W n) (L n) z≤ENNReal.ofReal C := by
  obtain ⟨C,hC,B,hB,E,hE,M,hRing,hOpen,hHits⟩ := exists_poissonDensityAndMultipleHitEstimates hδ hδ'
  refine ⟨C,hC,?_⟩
  intro W L hW hL hN hScale
  let a : ℝ := max 1 B
  have ha : 0<a := zero_lt_one.trans_le (le_max_left _ _)
  let τ (n : ℕ) := poissonCollarBlocks a (W n) (W n*L n)
  obtain ⟨hτ,_,hCollar⟩ := poissonCollarBlocks_singleCut_scale ha W L hW hL hN hScale
  filter_upwards [hτ.eventually_ge_atTop (max M 6),hCollar] with n hτM hCol z hz
  change max M 6≤τ n at hτM
  change 2*τ n+2*τ n<L n at hCol
  have hW₀ : 0<W n := Nat.succ_le_iff.mp (hW n)
  have hL₀ : 0<L n := by omega
  have hNW : 2*(W n:ℝ)≤((W n*L n:ℕ):ℝ) := by
    have hn : 2*W n≤W n*L n := by
      rw [Nat.mul_comm 2]
      exact Nat.mul_le_mul_left _ ((by decide : 2≤4).trans (hL n))
    exact_mod_cast hn
  have hW' : (1:ℝ)≤W n := by exact_mod_cast hW n
  have hLog : Real.log (2*(W n:ℝ))≤Real.log ((W n*L n:ℕ):ℝ) :=
    Real.log_le_log (by positivity) hNW
  have hLen : B*(W n:ℝ)*Real.log (2*(W n:ℝ))≤(L n:ℝ) := by
    calc
      _≤a*(W n:ℝ)*Real.log (2*(W n:ℝ)) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right 1 B) (Nat.cast_nonneg _))
          (Real.log_nonneg (by linarith))
      _≤a*(W n:ℝ)*Real.log ((W n*L n:ℕ):ℝ) :=
        mul_le_mul_of_nonneg_left hLog (by positivity)
      _≤((τ n-1:ℕ):ℝ) := poissonCollarBlocks_log_le _ _ _
      _≤(L n:ℝ) := by exact_mod_cast (show τ n-1≤L n by omega)
  refine ⟨?_,hOpen (W n) (L n) hW₀ (by omega) z hz⟩
  rw [← ENNReal.ofReal_toReal (finiteRingDensity_ne_top hW₀ hL₀ z)]
  exact ENNReal.ofReal_le_ofReal (hRing (W n) (L n) hW₀ (by omega) hLen z hz)

theorem exists_eventually_cutPair_density_upper {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1)
    (W L : ℕ → ℕ) (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop) (hScale : SingleCutBandwidthScale W L) :
    ∃ C≥0, ∀ᶠ n in atTop, ∀ z∈bulk (δ/2),
      finiteRingDensity (W n) (L n) z≤ENNReal.ofReal C ∧
        finiteOpenDensity (W n) (L n) z≤ENNReal.ofReal C := by
  obtain ⟨C,hC,h⟩ := exists_uniform_eventually_cutPair_density_upper hδ hδ'
  exact ⟨C,hC,h W L hW hL hN hScale⟩

set_option maxHeartbeats 2400000 in
/-- The rectangle-count part of Proposition 5.3. The rectangle can
depend on the matrix size and its aspect ratio may vary. -/
theorem tendsto_ringOpenCountGap_rectangles {δ U P : ℝ}
    (hδ : 0<δ) (hδ' : δ<1) (hU : 0≤U) (hP : 0≤P)
    (W L : ℕ → ℕ) (a b c d : ℕ → ℝ)
    (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : SingleCutBandwidthScale W L)
    (hab : ∀ n,a n<b n) (hcd : ∀ n,c n<d n)
    (hS : ∀ n,planarRectangle (a n) (b n) (c n) (d n)⊆bulk δ)
    (hArea : ∀ᶠ n in atTop, (b n-a n)*(d n-c n)≤U/((W n*L n:ℕ):ℝ))
    (hPerim : ∀ᶠ n in atTop, (b n-a n)+(d n-c n)≤P) :
    Tendsto (fun n ↦ ringOpenCountGap (W n) (L n)
      (planarRectangle (a n) (b n) (c n) (d n))) atTop (𝓝 0) := by
  let N (n : ℕ) : ℝ := (W n*L n:ℕ)
  let s (n : ℕ) := Real.sqrt (N n)
  let ρ (n : ℕ) := ((N n)^2)⁻¹
  let S (n : ℕ) := planarRectangle (a n) (b n) (c n) (d n)
  let T (n : ℕ) := planarRectangleLayer (a n) (b n) (c n) (d n) (ρ n)
  have hLn (n : ℕ) : 0<L n := (by decide : 0<4).trans_le (hL n)
  have hWn (n : ℕ) : 0<W n := Nat.succ_le_iff.mp (hW n)
  have hNr : Tendsto N atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hNr₀ (n : ℕ) : 0<N n := by
    change 0<((W n*L n:ℕ):ℝ)
    exact_mod_cast Nat.mul_pos (hWn n) (hLn n)
  have hInv : Tendsto (fun n ↦ (N n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hNr
  have hρ : Tendsto ρ atTop (𝓝 0) := by simpa [ρ,inv_pow] using hInv.pow 2
  have hρ₀ (n : ℕ) : 0<ρ n := by unfold ρ; positivity [hNr₀ n]
  have hs (n : ℕ) : 0<s n := Real.sqrt_pos.mpr (hNr₀ n)
  have hsN (n : ℕ) : 1*N n≤(s n)^2 := by simp [s,Real.sq_sqrt (hNr₀ n).le]
  obtain ⟨A,hA,B,hB,τ,hτ,hGap⟩ := exists_singleCut_diskControl hδ hδ'
    (D:=6) (by norm_num) zero_lt_one W L s hs hsN (Real.tendsto_sqrt_atTop.comp hNr) hW hL hN hScale
  obtain ⟨C,hC,hDensity⟩ := exists_eventually_cutPair_density_upper hδ hδ' W L hW hL hN hScale
  let E (n : ℕ) := (8*C*(P+4))*(N n)⁻¹+
    ((U*A/Real.pi)*((τ n:ℝ)/(L n:ℝ))+(U*B/Real.pi)*((N n)⁻¹)^3)
  have hE : Tendsto E atTop (𝓝 0) := by
    simpa [E] using (hInv.const_mul (8*C*(P+4))).add
      ((hτ.const_mul (U*A/Real.pi)).add ((hInv.pow 3).const_mul (U*B/Real.pi)))
  refine squeeze_zero' (Eventually.of_forall fun n ↦ ringOpenCountGap_nonneg _ _ _) ?_ hE
  filter_upwards [hGap 1 zero_lt_one,hDensity,hArea,hPerim,hNr.eventually_ge_atTop 1,
    (tendsto_order.mp hρ).2 (δ/16) (by positivity)] with n hGapN hDen hAreaN hPerimN hN₁ hρδ
  let μ := matrixLaw (W n) (L n)
  let X (A : BandMatrix (W n) (L n)) := orderedEigenvalues A
  let Y (A : BandMatrix (W n) (L n)) := orderedEigenvalues (cutPeriodicWrap A)
  have hX : Measurable X := measurable_orderedEigenvalues
  have hY : Measurable Y := hX.comp (measurePreserving_cutPeriodicWrap _ _).measurable
  have hSM : MeasurableSet (S n) := measurableSet_planarRectangle _ _ _ _
  have hTM : MeasurableSet (T n) := measurableSet_planarRectangleLayer _ _ _ _ _
  have hV : volume (S n)=ENNReal.ofReal ((b n-a n)*(d n-c n)) :=
    volume_planarRectangle (hab n).le (hcd n).le
  have hTV : volume (T n)≤ENNReal.ofReal (4*ρ n*((b n-a n)+(d n-c n)+4*ρ n)) :=
    volume_planarRectangleLayer_le (hab n).le (hcd n).le (hρ₀ n).le
  have hTF : volume (T n)≠∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hTV
  have hTsub : T n⊆bulk (δ/2) := fun w hw ↦
    expanded_planarRectangle_subset_bulk hδ hδ'.le (hab n) (hcd n)
      (hρ₀ n).le hρδ.le (hS n) hw.1
  let Δ := A*(s n*ρ n)^2*((τ n:ℝ)/(L n:ℝ))+B*(N n)^(-(6:ℝ))
  have hρ₁ : ρ n≤1 := by
    unfold ρ
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hN₁)
  have hRadius : s n*ρ n≤1 := by
    change Real.sqrt (N n)*((N n)^2)⁻¹≤1
    have hSq : N n≤(N n)^2 := by nlinarith
    have hSle : Real.sqrt (N n)≤N n := (Real.sqrt_le_iff.mpr ⟨(hNr₀ n).le,hSq⟩)
    exact (mul_le_mul_of_nonneg_right (hSle.trans hSq) (by positivity)).trans_eq (mul_inv_cancel₀ (by positivity))
  have hCount (w : ℂ) (hw : w∈S n) :
      (∫ A,|configurationDiskCount (X A) w (ρ n)-configurationDiskCount (Y A) w (ρ n)| ∂μ)≤Δ := by
    have hh := hGapN w (hS n hw) 0 (by simp) (s n*ρ n) (mul_nonneg (hs n).le (hρ₀ n).le) hRadius
    rw [zero_div,add_zero,mul_div_cancel_left₀ _ (hs n).ne'] at hh
    unfold ringOpenCountGap at hh
    simp_rw [configurationDiskCount,eigenvalueCountIn_cast_eq_sum] at hh ⊢
    exact hh
  have hComp := integral_abs_setCount_sub_le_of_diskComparison μ hX hY hSM hTM
    (hV ▸ ENNReal.ofReal_ne_top) (hρ₀ n)
    (fun w hw z hz ↦ mem_planarRectangle_iff_of_ball_of_notMem_layer (hρ₀ n).le hw hz) hCount
  have hTV' : (volume : Measure ℂ).real (T n)≤4*ρ n*(P+4) := by
    change (volume (T n)).toReal≤_
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hTV).trans ?_
    have hNonneg : 0≤4*ρ n*((b n-a n)+(d n-c n)+4*ρ n) :=
      mul_nonneg (by positivity) (by linarith [(hab n).le,(hcd n).le,(hρ₀ n).le])
    rw [ENNReal.toReal_ofReal hNonneg]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hPair := integral_cutPair_eigenvalueCountIn_le_of_density (hWn n) (hLn n) hTM hTF hC
    (fun w hw ↦ (hDen w (hTsub hw)).1) (fun w hw ↦ (hDen w (hTsub hw)).2)
  have hBoundary :
      (∫ A : BandMatrix (W n) (L n),(eigenvalueCountIn A (T n):ℝ)+
        (eigenvalueCountIn (cutPeriodicWrap A) (T n):ℝ) ∂μ)≤(8*C*(P+4))*(N n)⁻¹ := by
    refine hPair.trans ?_
    change 2*C*N n*volume.real (T n)≤_
    refine (mul_le_mul_of_nonneg_left hTV' (by positivity)).trans_eq ?_
    unfold ρ
    field_simp [(hNr₀ n).ne'] <;> ring
  have hArea' : (volume : Measure ℂ).real (S n)≤U/N n := by
    change (volume (S n)).toReal≤_
    rw [hV,ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr (hab n).le) (sub_nonneg.mpr (hcd n).le))]
    exact hAreaN
  have hMid :
      (Real.pi*(ρ n)^2)⁻¹*(volume.real (S n)*Δ)≤
        (U*A/Real.pi)*((τ n:ℝ)/(L n:ℝ))+(U*B/Real.pi)*((N n)⁻¹)^3 := by
    have hΔ : 0≤Δ := by unfold Δ; positivity
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hArea' hΔ) (by positivity)).trans_eq ?_
    unfold Δ s ρ
    rw [mul_pow,Real.sq_sqrt (hNr₀ n).le,Real.rpow_neg (hNr₀ n).le,Real.rpow_ofNat]
    field_simp [(hNr₀ n).ne',Real.pi_ne_zero]
    <;> ring
  dsimp only [X,Y] at hComp
  simp_rw [← eigenvalueCountIn_cast_eq_sum] at hComp
  change ringOpenCountGap (W n) (L n) (S n)≤_
  exact hComp.trans (add_le_add hBoundary hMid)

end NHBandPoisson
