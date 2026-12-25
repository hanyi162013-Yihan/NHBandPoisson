module

public import NHBandPoisson.GinibreMicroscopicDividedLimit
public import NHBandPoisson.GinibreMicroscopicUnfoldedUnits
public import NHBandPoisson.RingGinibreDividedContinuity
public import NHBandPoisson.GinibrePairCorrelation

/-! Microscopic factorial-density, vague-law and bounded-window
convergence for the original Gaussian block band ensemble. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

attribute [local irreducible] schurFlagFiniteDividedDensity ginibreOrbitalDiagonalIntegral
  ringGinibreSchurDividedDensity

set_option maxHeartbeats 4300000 in
theorem exists_ringGinibreSchurDividedDensity_error_le
    {δ V : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (hV : 0≤V) (k : ℕ) (hk : 0<k) :
    ∃ (C η : ℝ) (W₀ : ℕ),0<C ∧ 0<η ∧ ∀ {W L : ℕ},3≤L → W₀≤W → (L:ℝ)/W≤η →
      ∀ a∈bulk δ,∀ u : Fin k→ℂ,‖u‖≤V →
        |ringGinibreSchurDividedDensity W L k a u-ginibreDividedFactorialDensity u|≤
          C*ginibreCorrelationErrorScale W L := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨C,η,W₀,hC,hη,H⟩ := exists_ginibreMicroscopicDividedDensity_le hδ hδ' hV k
  let K := ginibreOrbitalCorrelationConstant (k+1)
  have hK : 0<K := ginibreOrbitalCorrelationConstant_pos _
  refine ⟨C/K,η,max W₀ (k+1),div_pos hC hK,hη,?_⟩
  intro W L hL hWide hRatio a ha u hu
  have hkW : k+1≤W := (le_max_right _ _).trans hWide
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hkW
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L≠0)
  let W := k+1+n
  let L := l+1
  have hW : 0<W := by unfold W; omega
  have hL₀ : 0<L := Nat.succ_pos l
  have hkm : k+1≤W := Nat.le_add_right _ _
  let d := schurFlagRingLayout (ringGinibreSchurSizeEq hW hL₀)
    (ringGinibreSchurComplementSizeEq hW hL₀ hkm)
  let p := schurFlagRingPivots d hkm
  let z (i : Fin (k+1)) := crossoverMicroscopicTestPoint (l+1:ℝ) (W:ℝ) a (u i)
  have ha' : δ≤1-‖a‖^2 := by
    change ‖a‖^2≤1-δ at ha
    linarith only [ha]
  have hRatio' : (l+1:ℝ)/(W:ℝ)≤η := by simpa only [Nat.cast_succ] using hRatio
  have hBound := H (n:=n) hL ((le_max_left _ _).trans hWide) hRatio' d p a ha' u hu
  let D := (schurFlagFiniteDividedDensity d p z).toReal / ginibreMicroscopicDividedScale (k+1) (W*L)
  let O := (ginibreOrbitalDiagonalIntegral u).re
  have hOrb : ginibreOrbitalDiagonalIntegral u=(O:ℂ) := by
    rw [ginibreOrbitalDiagonalIntegral_eq]
    simp only [O,ginibreOrbitalDiagonalIntegral_eq,Complex.ofReal_re]
  have hB : |D-O|≤C*Real.sqrt ((L:ℝ)/(W:ℝ)) := by
    change ‖((schurFlagFiniteDividedDensity d p z).toReal:ℂ)/
      (ginibreMicroscopicDividedScale (k+1) (W*L):ℂ)-ginibreOrbitalDiagonalIntegral u‖≤_ at hBound
    rw [← Complex.ofReal_div,hOrb,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hBound
    simpa only [L,Nat.cast_succ] using hBound
  have hD : ringGinibreSchurDividedDensity W L (k+1) a u=D/K := by
    let z' (i : Fin (k+1)) := crossoverMicroscopicTestPoint (L:ℝ) (W:ℝ) a (u i)
    have hZ : z'=z := by
      funext i
      unfold z' z L
      rw [Nat.cast_succ]
    have h := ringGinibreSchurDividedDensity_eq_calibrated hW hL₀ hkm a u
    change ringGinibreSchurDividedDensity W L (k+1) a u=
      (schurFlagFiniteDividedDensity d p z').toReal/ginibreMicroscopicDividedScale (k+1) (W*L)/K at h
    rwa [hZ] at h
  rw [hD,ginibreCorrelationErrorScale_eq_sqrt_ratio hW]
  change |D/K-O/K|≤C/K*Real.sqrt ((L:ℝ)/(W:ℝ))
  rw [← sub_div,abs_div,abs_of_pos hK]
  exact (div_le_div_of_nonneg_right hB hK.le).trans_eq (by ring)

theorem theorem1_5_ringGinibreCorrelationEstimate
    {δ V : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (hV : 0≤V) (k : ℕ) (hk : 0<k) :
    ∃ (C η : ℝ) (W₀ : ℕ),0<C ∧ 0<η ∧ ∀ {W L : ℕ},3≤L → W₀≤W → (L:ℝ)/W≤η →
      ∀ a∈bulk δ,∀ u : Fin k→ℂ,‖u‖≤V →
        |ringGinibreSchurDensity W L k a u-ginibreFactorialDensity u|≤
          C*ginibreCorrelationErrorScale W L*squaredVandermonde u := by
  obtain ⟨C,η,W₀,hC,hη,H⟩ := exists_ringGinibreSchurDividedDensity_error_le hδ hδ' hV k hk
  refine ⟨C,η,W₀,hC,hη,?_⟩
  intro W L hL hW hRatio a ha u hu
  rw [ringGinibreSchurDensity_abs_sub_eq_vandermonde_mul_divided,mul_comm]
  exact mul_le_mul_of_nonneg_right (H hL hW hRatio a ha u hu) (sq_nonneg _)

theorem exists_ringGinibreOnePoint_error_le {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ (C η : ℝ) (W₀ : ℕ),0<C ∧ 0<η ∧ ∀ {W L : ℕ},3≤L → W₀≤W → (L:ℝ)/W≤η →
      ∀ a∈bulk δ,|ringGinibreSchurDensity W L 1 a 0-Real.pi⁻¹|≤C*ginibreCorrelationErrorScale W L := by
  obtain ⟨C,η,W₀,hC,hη,H⟩ := theorem1_5_ringGinibreCorrelationEstimate hδ hδ' (le_refl (0:ℝ)) 1 (by omega)
  refine ⟨C,η,W₀,hC,hη,?_⟩
  intro W L hL hW hRatio a ha
  have h := H hL hW hRatio a ha 0 (by simp)
  have hV : squaredVandermonde (0 : Fin 1→ℂ)=1 := by
    simp [squaredVandermonde,Matrix.vandermonde]
  rwa [ginibreFactorialDensity_one,hV,mul_one] at h

set_option maxHeartbeats 4800000 in
theorem hasRingGinibreDividedSchurEstimate
    {W L : ℕ→ℕ} {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1)
    (hWide : Tendsto (fun n ↦ (W n:ℝ)/ginibreUnfoldingScale (W n) (L n)) atTop atTop)
    (hL : ∀ᶠ n in atTop,3≤L n) : HasRingGinibreDividedSchurEstimate W L δ := by
  intro k hk R hR
  obtain ⟨C,η,W₀,hC,hη,H⟩ := exists_ringGinibreSchurDividedDensity_error_le hδ hδ' hR.le k hk
  have hWidth := eventually_large_ringGinibreWidth hWide (hL.mono fun _ hn ↦ by omega)
    (show 0<W₀+1 by omega)
  have hErr := (tendsto_ginibreCorrelationErrorScale_zero W L hWide).eventually
    (gt_mem_nhds (Real.sqrt_pos.mpr hη))
  refine ⟨C,hC.le,?_⟩
  filter_upwards [hWidth,hL,hErr] with n hn hnL hSmall a ha x hx hxinj
  have hRatio : (L n:ℝ)/(W n:ℝ)≤η := by
    rw [ginibreCorrelationErrorScale_eq_sqrt_ratio hn.1] at hSmall
    exact le_of_not_gt (fun h ↦ (not_lt_of_ge (Real.sqrt_le_sqrt h.le)) hSmall)
  have hX : ‖x‖≤R := (pi_norm_le_iff_of_nonneg hR.le).mpr hx
  rw [← ginibreDividedFactorialDensity_of_injective x hxinj]
  exact H hnL (Nat.le_succ W₀ |>.trans hn.2.2) hRatio a ha x hX

theorem theorem1_5_ringGinibreReferenceLaw
    {W L : ℕ→ℕ} {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1)
    (hWide : Tendsto (fun n ↦ (W n:ℝ)/ginibreUnfoldingScale (W n) (L n)) atTop atTop)
    (hL : ∀ᶠ n in atTop,3≤L n) (a : ℕ→ℂ) (ha : ∀ n,a n∈bulk δ) :
    Tendsto (fun n ↦ scaledBandSpectralPointProcessLaw (matrixLaw (W n) (L n))
      (ginibreUnfoldingScale (W n) (L n)) (a n)) atTop (𝓝 ginibreReferenceLaw) :=
  tendsto_ringGinibreReferenceLaw_of_dividedSchurEstimate (hasRingGinibreDividedSchurEstimate hδ hδ' hWide hL)
    hWide (hL.mono fun _ hn ↦ by omega) a ha

theorem theorem1_5_ringGinibreReferenceVariation
    {W L : ℕ→ℕ} {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1)
    (hWide : Tendsto (fun n ↦ (W n:ℝ)/ginibreUnfoldingScale (W n) (L n)) atTop atTop)
    (hL : ∀ᶠ n in atTop,3≤L n) {B : Set ℂ} (hB : MeasurableSet B) (hBound : Bornology.IsBounded B)
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n in atTop,∀ a∈bulk δ,∀ E : Set PlanarVagueMeasure,MeasurableSet E →
      |((scaledBandSpectralPointProcessLaw (matrixLaw (W n) (L n))
        (ginibreUnfoldingScale (W n) (L n)) a : Measure PlanarVagueMeasure).map (fun p ↦ p.restrict B)).real E-
        ((ginibreReferenceLaw : Measure PlanarVagueMeasure).map (fun p ↦ p.restrict B)).real E|<ε :=
  eventually_uniform_ringGinibreReferenceVariation_of_dividedSchurEstimate
    (hasRingGinibreDividedSchurEstimate hδ hδ' hWide hL) hWide (hL.mono fun _ hn ↦ by omega) hB hBound hε

end NHBandPoisson
