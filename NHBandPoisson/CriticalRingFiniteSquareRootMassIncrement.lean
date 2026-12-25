module

public import NHBandPoisson.QuadraticRingSquareRootMassIncrement

/-! The adjacent physical square-root mass increment has mean square
of order the reciprocal number of blocks. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

theorem dist_quadraticRingSiteTime_one_zero {L : ℕ} (hL : 2 ≤ L) :
    letI : NeZero L := ⟨by omega⟩
    dist (quadraticRingSiteTime (1:Fin L)) (quadraticRingSiteTime (0:Fin L)) = (L:ℝ)⁻¹ := by
  let : NeZero L := ⟨by omega⟩
  have hOne : (1:Fin L).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < L)]
  change |((1:Fin L).val:ℝ)/(L:ℝ)-((0:Fin L).val:ℝ)/(L:ℝ)| = _
  rw [hOne]
  have hInv : 0 ≤ (L:ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg L)
  simp [one_div,abs_of_nonneg hInv]

def ringAdjacentSqrtMassSq (k : ℕ) (f : C(unitInterval, ℝ)) : ℝ :=
  ((k+1:ℕ):ℝ)*(Real.sqrt (f (quadraticRingSiteTime (1:Fin (k+1))))-
    Real.sqrt (f (quadraticRingSiteTime (0:Fin (k+1)))))^2

theorem continuous_ringAdjacentSqrtMassSq (k : ℕ) : Continuous (ringAdjacentSqrtMassSq k) :=
  ((Real.continuous_sqrt.comp (continuous_eval_const _)).sub
    (Real.continuous_sqrt.comp (continuous_eval_const _))).fun_pow 2 |>.const_mul _

theorem ringAdjacentSqrtMassSq_nonneg (k : ℕ) (f : C(unitInterval, ℝ)) :
    0 ≤ ringAdjacentSqrtMassSq k f :=
  mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

theorem ringAdjacentSqrtMassSq_le (k : ℕ) (f : C(unitInterval, ℝ)) :
    ringAdjacentSqrtMassSq k f ≤ 2*((k+1:ℕ):ℝ)*‖f‖ := by
  let s := quadraticRingSiteTime (1:Fin (k+1))
  let t := quadraticRingSiteTime (0:Fin (k+1))
  have hBound (u : unitInterval) : Real.sqrt (f u)^2 ≤ ‖f‖ := by
    by_cases h : 0 ≤ f u
    · rw [Real.sq_sqrt h]
      exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm u)
    · simp [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h)]
  have hProd := mul_nonneg (Real.sqrt_nonneg (f s)) (Real.sqrt_nonneg (f t))
  have hSq : (Real.sqrt (f s)-Real.sqrt (f t))^2 ≤ 2*‖f‖ := by
    nlinarith only [hBound s,hBound t,hProd]
  unfold ringAdjacentSqrtMassSq
  calc
    _ ≤ ((k+1:ℕ):ℝ)*(2*‖f‖) := mul_le_mul_of_nonneg_left hSq (Nat.cast_nonneg _)
    _ = _ := by ring

set_option maxHeartbeats 4000000 in
theorem exists_eventually_integral_ringAdjacentSqrtMassSq_pow_rightEigenline_le
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n+1) (hz : ∀ n, ‖z n‖ ≤ 1)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hRatio : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (hEnergy : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)*‖z n‖^2 ≤ B)
    (hBulk : ∀ᶠ n in atTop, ‖z n‖^2 ≤ 1-(1/2:ℝ)) (p : ℕ) (hp : 0 < p) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop,
      let S := ringScaledBlockMassReadout (k n+1) ((m n+2:ℕ):ℝ)
      let P := (rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n) :
        Measure (RingIncrements (k n+1)))
      (∫ y, (ringAdjacentSqrtMassSq (k n) (S y))^p ∂P) ≤ C := by
  obtain ⟨K,hK,d,hd,hCmp⟩ := exists_eventually_integral_rightEigenline_le_for_polynomial_tests
    m k z hk hz hWidth hBulk hA.le hB hRatio hEnergy (3*p)
  obtain ⟨C,hC,hRef⟩ := exists_integral_sqrtMassIncrement_evenPow_quadraticRing_le
    (by norm_num : (0:ℝ) < 1/2) (by norm_num) hA (p*2) (by positivity)
  refine ⟨1+K*Real.sqrt C,by positivity,?_⟩
  filter_upwards [hCmp,hRatio,hBulk,hWidth.eventually_ge_atTop (4*A^2),
    hd.eventually (Iio_mem_nhds zero_lt_one)] with n hCmp' hRatio' hBulk' hLarge hSmall S P
  let L := k n+1
  let W : ℝ := (m n+2:ℕ)
  let Q := (quadraticRingGaussianIncrementLaw (‖z n‖^2) W (k n) : Measure (RingIncrements L))
  let F (y : RingIncrements L) := (ringAdjacentSqrtMassSq (k n) (S y))^p
  let s := quadraticRingSiteTime (1:Fin L)
  let t := quadraticRingSiteTime (0:Fin L)
  have hW : 0 < W := by dsimp [W]; positivity
  have hL : 0 < (L:ℝ) := by dsimp [L]; positivity
  have hL' : 2 ≤ L := (by decide : 2 ≤ 4).trans (hk n)
  have hF : Measurable F := (((continuous_ringAdjacentSqrtMassSq _).comp
    (continuous_ringScaledBlockMassReadout (Nat.succ_pos _) W)).fun_pow p).measurable
  have hSize (y : RingIncrements L) : ringAdjacentSqrtMassSq (k n) (S y) ≤ W^3 := by
    have hLBound : (L:ℝ) ≤ A*W := (div_le_iff₀ hW).mp hRatio'
    have hLL : (L:ℝ)^2 ≤ A^2*W^2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ hL.le hLBound 2
    calc
      _ ≤ 2*(L:ℝ)*‖S y‖ := ringAdjacentSqrtMassSq_le _ _
      _ ≤ 2*(L:ℝ)*(2*(L:ℝ)) := mul_le_mul_of_nonneg_left
        (norm_ringScaledBlockMassReadout_le_length (k n) hW y) (by positivity)
      _ ≤ (4*A^2)*W^2 := by nlinarith only [hLL]
      _ ≤ W^3 := by
        have h : 4*A^2 ≤ W := hLarge
        calc
          _ ≤ W*W^2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
          _ = _ := by ring
  have hDom (y : RingIncrements L) : |F y| ≤ W^(3*p) := by
    rw [abs_of_nonneg (show 0 ≤ F y from pow_nonneg (ringAdjacentSqrtMassSq_nonneg _ _) _),pow_mul]
    exact pow_le_pow_left₀ (ringAdjacentSqrtMassSq_nonneg _ _) (hSize y) p
  have hDist : dist s t = (L:ℝ)⁻¹ := dist_quadraticRingSiteTime_one_zero hL'
  have hRef' := hRef (sq_nonneg ‖z n‖) hBulk' hW (k n) hRatio' s t
  change (∫ y, (Real.sqrt (S y s)-Real.sqrt (S y t))^((p*2)*2) ∂Q) ≤ C*(dist s t)^(p*2) at hRef'
  have hSq : (∫ y, (F y)^2 ∂Q) ≤ C := by
    change (∫ y, (((L:ℝ)*(Real.sqrt (S y s)-Real.sqrt (S y t))^2)^p)^2 ∂Q) ≤ C
    rw [hDist] at hRef'
    simp only [← pow_mul,mul_pow,integral_const_mul]
    rw [show 2*p*2 = p*2*2 by omega]
    refine (mul_le_mul_of_nonneg_left hRef' (pow_nonneg hL.le _)).trans_eq ?_
    rw [inv_pow]
    field_simp [pow_ne_zero _ hL.ne']
  exact (le_abs_self _).trans ((hCmp' F hF hDom).trans
    (add_le_add hSmall.le (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hSq) hK.le)))

theorem exists_eventually_integral_ringAdjacentSqrtMassSq_pow_window_le
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hRatio : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)*(r n)^2 ≤ B)
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    (p : ℕ) (hp : 0 < p) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ left : Bool,
      let μ := (ringWindowScaledMassProbability (W := m n+2) (k n) left (U n) : Measure C(unitInterval, ℝ))
      let G (f : C(unitInterval, ℝ)) := (ringAdjacentSqrtMassSq (k n) f)^p
      Integrable G μ ∧ (∫ f, G f ∂μ) ≤ C := by
  let E (n : ℕ) := {z : ℂ | ‖z‖ ≤ r n}
  let F (n : ℕ) (z : ℂ) :=
    ∫ y, (ringAdjacentSqrtMassSq (k n) (ringScaledBlockMassReadout (k n+1) ((m n+2:ℕ):ℝ) y))^p
      ∂(rightEigenlineIncrementLaw (m n) (k n) (hk n) z : Measure (RingIncrements (k n+1)))
  have hE (n : ℕ) : (E n).Nonempty := ⟨0,by simpa only [E,mem_ofPred_eq,norm_zero] using hr n⟩
  have hSel (z : ℕ → ℂ) (hz : ∀ n, z n ∈ E n) : ∃ C : ℝ, ∀ᶠ n in atTop, F n (z n) ≤ C := by
    have hn (n : ℕ) : ‖z n‖ ≤ r n := hz n
    have hOne (n : ℕ) : ‖z n‖ ≤ 1 := (hn n).trans (hr' n)
    have hEnergy : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)*‖z n‖^2 ≤ B := by
      filter_upwards [hRadius] with n h
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hn n) 2) (Nat.cast_nonneg _)).trans h
    have hBulk : ∀ᶠ n in atTop, ‖z n‖^2 ≤ 1-(1/2:ℝ) := by
      filter_upwards [hEnergy,hK.eventually_ge_atTop (Nat.ceil (2*B))] with n h hBig
      have hLn : (2*B:ℝ) ≤ ((k n+1:ℕ):ℝ) := (Nat.le_ceil _).trans
        (by exact_mod_cast hBig.trans (Nat.le_succ _))
      have hLn' : 0 < ((k n+1:ℕ):ℝ) := by positivity
      rw [show 1-(1/2:ℝ) = 1/2 by norm_num]
      apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
      apply le_of_mul_le_mul_left _ hLn'
      nlinarith only [h,hLn]
    obtain ⟨C,_,h⟩ := exists_eventually_integral_ringAdjacentSqrtMassSq_pow_rightEigenline_le
      m k z hk hOne hWidth hA hB hRatio hEnergy hBulk p hp
    exact ⟨C,h⟩
  obtain ⟨C,hC⟩ := exists_eventually_forall_mem_le_of_along_selections E hE F hSel
  refine ⟨max C 1,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  filter_upwards [hC,hCount] with n hn hPos left μ G
  let W := m n+2
  let L := k n+1
  let H := markedRingScaledBlockMassReadout (W := W) (k n)
  let ν := orientedRingEigenpairCountingMeasure W L left
  let D := U n ×ˢ (univ : Set (BandMatrix W L))
  let f₀ := ringScaledBlockMassPath L (Real.sqrt ((L:ℝ)/(W:ℝ))) 0
  have hH := measurable_markedRingScaledBlockMassReadout W (k n)
  have hG : Measurable G := ((continuous_ringAdjacentSqrtMassSq (k n)).fun_pow p).measurable
  have hG₀ (f : C(unitInterval, ℝ)) : 0 ≤ G f := pow_nonneg (ringAdjacentSqrtMassSq_nonneg _ _) p
  have hKernel (z : ℂ) (hz : ‖z‖ ≤ r n) :
      let κ := rightPointwiseEigenlineKernel (m n+1) (k n) z
      (0 ≤ᵐ[κ] G ∘ H) ∧ Integrable (G ∘ H) κ ∧ (∫ P, G (H P) ∂κ) ≤ max C 1 := by
    intro κ
    let T (P : BandMatrix W L) := pinnedIncrementEquiv (k n) (markedLogMassProfile P)
    let S := ringScaledBlockMassReadout L (W:ℝ)
    let Q := (rightEigenlineIncrementLaw (m n) (k n) (hk n) z : Measure (RingIncrements L))
    have hT : Measurable T := (pinnedIncrementEquiv (k n)).continuous.measurable.comp measurable_markedLogMassProfile
    have hGS : Measurable (G ∘ S) := hG.comp (continuous_ringScaledBlockMassReadout (Nat.succ_pos _) _).measurable
    have hI : Integrable (G ∘ S) Q := by
      apply integrable_of_measurable_abs_le (M := (2*(L:ℝ)*(2*(L:ℝ)))^p) hGS
      intro y
      change |G (S y)| ≤ _
      rw [abs_of_nonneg (hG₀ _)]
      apply pow_le_pow_left₀ (ringAdjacentSqrtMassSq_nonneg _ _) _ p
      exact (ringAdjacentSqrtMassSq_le _ _).trans (mul_le_mul_of_nonneg_left
        (norm_ringScaledBlockMassReadout_le_length (k n) (by dsimp [W]; positivity) y) (by positivity))
    have hMap : Q = κ.map T := rfl
    refine ⟨ae_of_all _ fun P ↦ hG₀ (H P),
      (integrable_map_measure hGS.aestronglyMeasurable hT.aemeasurable).mp (hMap ▸ hI),?_⟩
    have hInt : (∫ P, G (H P) ∂κ) = F n z := by
      change (∫ P, G (H P) ∂κ) = ∫ y, (G ∘ S) y ∂Q
      rw [hMap,integral_map hT.aemeasurable hGS.aestronglyMeasurable]
      rfl
    rw [hInt]
    exact (hn z hz).trans (le_max_left _ _)
  have hWin := integrable_and_integral_countingMeasure_le_of_pointwise_nonnegative (hk n)
    (hU n) (hSub n) (hG.comp hH) (by positivity : 0 ≤ max C 1) hKernel
  have hBnd : IntegrableOn (G ∘ H ∘ Prod.snd) D ν ∧
      (∫ a in D, G (H a.2) ∂ν) ≤ max C 1*ν.real D := by
    cases left
    · exact hWin.1
    · exact hWin.2
  have hMass : ν.real D = (expectedSpectrum (matrixLaw W L)).real (U n) := by
    rw [measureReal_def,measureReal_def]
    have hEq : ν D = expectedSpectrum (matrixLaw W L) (U n) := by
      cases left
      · exact rightEigenpairCountingMeasure_prod_univ_eq_expectedSpectrum (hU n)
      · exact leftEigenpairCountingMeasure_prod_univ_eq_expectedSpectrum (hU n)
    rw [hEq]
  exact integrable_and_integral_ringWindowMarkProbability_le f₀ left (hU n) hPos
    hH hG hBnd.1 (hMass ▸ hBnd.2)

theorem exists_eventually_integral_ringAdjacentSqrtMassSq_rightEigenline_le
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n+1) (hz : ∀ n, ‖z n‖ ≤ 1)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hRatio : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (hEnergy : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)*‖z n‖^2 ≤ B)
    (hBulk : ∀ᶠ n in atTop, ‖z n‖^2 ≤ 1-(1/2:ℝ)) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop,
      let S := ringScaledBlockMassReadout (k n+1) ((m n+2:ℕ):ℝ)
      let P := (rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n) :
        Measure (RingIncrements (k n+1)))
      (∫ y, ringAdjacentSqrtMassSq (k n) (S y) ∂P) ≤ C :=
  exists_eventually_integral_ringAdjacentSqrtMassSq_pow_rightEigenline_le
    m k z hk hz hWidth hA hB hRatio hEnergy hBulk 1 zero_lt_one
    |>.imp fun C h ↦ ⟨h.1,by simpa only [pow_one] using h.2⟩

theorem exists_eventually_integral_ringAdjacentSqrtMassSq_window_le
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hRatio : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)*(r n)^2 ≤ B)
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n)) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ left : Bool,
      let μ := (ringWindowScaledMassProbability (W := m n+2) (k n) left (U n) : Measure C(unitInterval, ℝ))
      Integrable (ringAdjacentSqrtMassSq (k n)) μ ∧ (∫ f, ringAdjacentSqrtMassSq (k n) f ∂μ) ≤ C := by
  obtain ⟨C,hC,h⟩ := exists_eventually_integral_ringAdjacentSqrtMassSq_pow_window_le
    m k hk hK hWidth hA hB hRatio r hr hr' hRadius U hU hSub hCount 1 zero_lt_one
  refine ⟨C,hC,h.mono fun n hn left ↦ ?_⟩
  simpa only [pow_one] using hn left

end NHBandPoisson
