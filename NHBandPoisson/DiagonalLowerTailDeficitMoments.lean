module

public import NHBandPoisson.DiagonalLowerTailDeficitLimit
public import NHBandPoisson.ConditionalLowerTailDeficitMoments
public import NHBandPoisson.BoundedProbabilityTailControl
public import NHBandPoisson.RealWassersteinOneReverseTriangle

/-! A slow small-energy cutoff transfers every deficit moment
correction and the sharp transport rate to finite laws. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

set_option maxHeartbeats 7200000 in
theorem exists_diagonal_lowerTailDeficitLaw_moment_and_wassersteinCorrections
    {ι : Type*} {S : ℕ → Set ι} (hS : Monotone S) {P : ℕ → ι → ProbabilityMeasure ℝ}
    (hP : ∀ n i, ∀ᵐ x ∂(P n i : Measure ℝ), 0 ≤ x)
    {Q : ProbabilityMeasure ℝ} (hQ : ∀ᵐ x ∂(Q : Measure ℝ), 0 ≤ x)
    (hAtom : ∀ t : ℝ, (Q : Measure ℝ) {t} = 0)
    (hQPos : ∀ t > 0, 0 < (Q : Measure ℝ).real (Iic t)) {β C κ : ℝ} (hβ : 0 < β) (hC : 0 < C)
    (hTail : Tendsto (fun t : ℝ ↦ Real.exp (β/t)*(Q : Measure ℝ).real (Iic t))
      (𝓝[>] (0:ℝ)) (𝓝 C))
    (hSlope : Tendsto (fun t : ℝ ↦ (Real.exp (β/t)*(Q : Measure ℝ).real (Iic t)-C)/t)
      (𝓝[>] (0:ℝ)) (𝓝 κ))
    (hModel : ∀ k : ℕ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ i ∈ S k, ∀ t : ℝ,
      |(P n i : Measure ℝ).real (Iic t)-(Q : Measure ℝ).real (Iic t)| < ε) :
    let R := exponentialLowerTailDeficitLimitLaw β hβ
    ∃ N : ℕ → ℕ, Monotone N ∧ Tendsto N atTop atTop ∧
      (∀ m k : ℕ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ i ∈ S k,
        let x := ((N n:ℝ)+1)⁻¹
        let M := ∫ y : ℝ, y^(m+1) ∂(lowerTailDeficitLaw (P n i) x : Measure ℝ)
        |(M-Real.Gamma ((m:ℝ)+2)/β^(m+1))/x+
          ((m:ℝ)+1)*Real.Gamma ((m:ℝ)+3)/β^(m+2)| < ε) ∧
      (∀ k : ℕ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ i ∈ S k,
        let x := ((N n:ℝ)+1)⁻¹
        |(realWassersteinOne (lowerTailDeficitLaw (P n i) x) R).toReal/x-2/β^2| < ε) := by
  intro R
  obtain ⟨N,hMono,hN,hA⟩ := exists_diagonal_lowerTailDeficitLaw_all_scaled_approximations
    hS hAtom hQPos hC hTail hModel
  let x (n : ℕ) := ((N n:ℝ)+1)⁻¹
  have hx₀ (n : ℕ) : 0 < x n := by unfold x; positivity
  have hX : Tendsto x atTop (𝓝[>] (0:ℝ)) :=
    (tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)).comp hN
  let Qd := lowerTailDeficitLaw Q
  let Pd (n : ℕ) (i : ι) := lowerTailDeficitLaw (P n i) (x n)
  have hL := lowerTailDeficitLaw_moment_and_wassersteinCorrections Q hQ hAtom hQPos hβ hC hTail hSlope
  have hQd (n : ℕ) : ∀ᵐ y ∂(Qd (x n) : Measure ℝ), y ∈ Icc 0 (x n)⁻¹ :=
    ae_mem_Icc_lowerTailDeficitLaw Q hQ (hx₀ n) (hQPos _ (hx₀ n))
  refine ⟨N,hMono,hN,?_,?_⟩
  · intro m k ε hε
    let L := Real.Gamma ((m:ℝ)+2)/β^(m+1)
    let K := -(((m:ℝ)+1)*Real.Gamma ((m:ℝ)+3)/β^(m+2))
    let M (A : ProbabilityMeasure ℝ) := ∫ y : ℝ, y^(m+1) ∂(A : Measure ℝ)
    have hRef := Metric.tendsto_nhds.mp ((hL.1 m).comp hX) (ε/2) (half_pos hε)
    filter_upwards [hA (m+2) k (ε/2) (half_pos hε),hRef] with n hA hRef i hi
    have hx : 0 < x n := hx₀ n
    obtain ⟨hp,hTailDiff⟩ := hA i hi
    have hPd : ∀ᵐ y ∂(Pd n i : Measure ℝ), y ∈ Icc 0 (x n)⁻¹ :=
      ae_mem_Icc_lowerTailDeficitLaw (P n i) (hP n i) hx hp
    let δ := (ε/2)*(x n)^(m+2)
    have hDiff (t : ℝ) : |(Pd n i : Measure ℝ).real (Ioi t)-
        (Qd (x n) : Measure ℝ).real (Ioi t)| ≤ δ :=
      ((div_lt_iff₀ (pow_pos hx (m+2))).mp (hTailDiff t)).le
    have hBound := (integral_weighted_abs_tail_sub_and_moment_le_of_boundedSupport
      (inv_nonneg.mpr hx.le) hPd (hQd n) hDiff m).2
    have hδ : δ*((x n)⁻¹)^(m+1) = (ε/2)*x n := by
      change (ε/2)*(x n)^(m+2)*((x n)⁻¹)^(m+1) = (ε/2)*x n
      rw [show (x n)^(m+2) = (x n)^(m+1)*x n by rw [pow_succ],inv_pow (x n) (m+1)]
      field_simp [hx.ne']
    have hClose : |(M (Pd n i)-M (Qd (x n)))/x n| ≤ ε/2 := by
      rw [abs_div,abs_of_pos hx]
      exact (div_le_iff₀ hx).mpr (hBound.trans_eq hδ)
    have hLimit : |(M (Qd (x n))-L)/x n-K| < ε/2 := by
      simpa only [Real.dist_eq,Function.comp_def] using hRef
    change |(M (Pd n i)-L)/x n+((m:ℝ)+1)*Real.Gamma ((m:ℝ)+3)/β^(m+2)| < ε
    have hK : -K = ((m:ℝ)+1)*Real.Gamma ((m:ℝ)+3)/β^(m+2) := by unfold K; ring
    rw [← hK,← sub_eq_add_neg]
    rw [show (M (Pd n i)-L)/x n-K =
      (M (Pd n i)-M (Qd (x n)))/x n+((M (Qd (x n))-L)/x n-K) by ring]
    exact (abs_add_le _ _).trans_lt ((add_lt_add_of_le_of_lt hClose hLimit).trans_eq (by ring))
  · intro k ε hε
    have hRef := Metric.tendsto_nhds.mp (hL.2.comp hX) (ε/2) (half_pos hε)
    filter_upwards [hA 2 k (ε/2) (half_pos hε),hRef] with n hA hRef i hi
    have hx : 0 < x n := hx₀ n
    obtain ⟨hp,hTailDiff⟩ := hA i hi
    have hPd : ∀ᵐ y ∂(Pd n i : Measure ℝ), y ∈ Icc 0 (x n)⁻¹ :=
      ae_mem_Icc_lowerTailDeficitLaw (P n i) (hP n i) hx hp
    let δ := (ε/2)*(x n)^2
    have hDiff (t : ℝ) : |(Pd n i : Measure ℝ).real (Ioi t)-
        (Qd (x n) : Measure ℝ).real (Ioi t)| ≤ δ := ((div_lt_iff₀ (pow_pos hx 2)).mp (hTailDiff t)).le
    have hBound := toReal_realWassersteinOne_le_of_uniform_tail_boundedSupport
      (inv_nonneg.mpr hx.le) hPd (hQd n) hDiff
    have hδ : δ*(x n)⁻¹ = (ε/2)*x n := by unfold δ; field_simp [hx.ne']
    have hI₁ : Integrable id (Pd n i : Measure ℝ) := by
      change Integrable (fun y : ℝ ↦ y) (Pd n i : Measure ℝ)
      simpa only [pow_one] using integrable_pow_of_ae_mem_nonnegative_Icc hPd 1
    have hI₂ : Integrable id (Qd (x n) : Measure ℝ) := by
      change Integrable (fun y : ℝ ↦ y) (Qd (x n) : Measure ℝ)
      simpa only [pow_one] using integrable_pow_of_ae_mem_nonnegative_Icc (hQd n) 1
    have hI₃ : Integrable id (R : Measure ℝ) := by
      change Integrable (fun y : ℝ ↦ y) (gammaMeasure 1 β)
      simpa only [pow_one] using integrable_realShapeGamma_pow zero_lt_one hβ 1
    let Y := realWassersteinOne (Pd n i) R
    let Z := realWassersteinOne (Qd (x n)) R
    have hRev : |Y.toReal-Z.toReal| ≤ (realWassersteinOne (Pd n i) (Qd (x n))).toReal :=
      abs_toReal_realWassersteinOne_sub_le (hPd.mono fun _ hx ↦ hx.1)
        ((hQd n).mono fun _ hx ↦ hx.1) (ae_realShapeGamma_nonneg 1 β) hI₁ hI₂ hI₃
    have hClose : |(Y.toReal-Z.toReal)/x n| ≤ ε/2 := by
      rw [abs_div,abs_of_pos hx]
      exact (div_le_iff₀ hx).mpr (hRev.trans (hBound.trans_eq hδ))
    have hLimit : |Z.toReal/x n-2/β^2| < ε/2 := by
      simpa only [Real.dist_eq,Function.comp_def] using hRef
    change |Y.toReal/x n-2/β^2| < ε
    rw [show Y.toReal/x n-2/β^2 = (Y.toReal-Z.toReal)/x n+(Z.toReal/x n-2/β^2) by ring]
    exact (abs_add_le _ _).trans_lt ((add_lt_add_of_le_of_lt hClose hLimit).trans_eq (by ring))

end NHBandPoisson
