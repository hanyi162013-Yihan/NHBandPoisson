module

public import NHBandPoisson.ExpandedGinibreDensity
public import NHBandPoisson.RingGinibreMicroscopicLimit

/-! Equation (1.3) with a common constant for the factorial density
and its continuous quotient. The constants in the finite estimate are
chosen before the sequence of matrix sizes. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

variable {k W L : ℕ}

/-- A continuous extension of f divided by the squared Vandermonde.
The factorization also holds exactly at repeated arguments. -/
def ExpandedGinibreQuotient (f q : (Fin k → ℂ) → ℝ) : Prop :=
  Continuous q ∧ (∀ u, f u = squaredVandermonde u * q u) ∧
  ∀ u, Function.Injective u → q u = f u / squaredVandermonde u

theorem ExpandedGinibreQuotient.unique {f q q' : (Fin k → ℂ) → ℝ}
    (h : ExpandedGinibreQuotient f q) (h' : ExpandedGinibreQuotient f q') : q = q' := by
  have he : {u : Fin k → ℂ | Function.Injective u} ⊆ {u | q u = q' u} :=
    fun u hu ↦ (h.2.2 u hu).trans (h'.2.2 u hu).symm
  exact funext fun u ↦ closure_minimal he (isClosed_eq h.1 h'.1) (dense_injective_ginibreSpectra k u)

theorem expanded_ginibre_quotient (k : ℕ) :
    ExpandedGinibreQuotient (k:=k) ginibreFactorialDensity ginibreDividedFactorialDensity :=
  ⟨continuous_ginibreDividedFactorialDensity,ginibreFactorialDensity_eq_squaredVandermonde_mul_divided,
    ginibreDividedFactorialDensity_of_injective⟩

theorem expanded_ginibre_ring_quotient (a : ℂ)
    (h : Continuous (ringGinibreSchurDividedDensity W L k a)) :
    ExpandedGinibreQuotient (ringGinibreSchurDensity W L k a) (ringGinibreSchurDividedDensity W L k a) := by
  refine ⟨h,fun _ ↦ rfl,?_⟩
  intro u hu
  have hv : squaredVandermonde u ≠ 0 :=
    pow_ne_zero _ (norm_ne_zero_iff.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hu))
  rw [ringGinibreSchurDensity,mul_div_cancel_left₀ _ hv]

/-- The physical factorial measure is evaluated at scale one. The same
ρ gives the microscopic density at every center a. Both estimates apply
to every tuple in the closed polydisk, including repeated arguments. -/
def ExpandedGinibreCorrelations (W L k : ℕ) (δ R C : ℝ) : Prop :=
  (∀ u : Fin k → ℂ, (ginibreFactorialDensity u : ℂ) = (ginibreKernelMatrix u).det) ∧
  ExpandedGinibreQuotient (k:=k) ginibreFactorialDensity ginibreDividedFactorialDensity ∧
  ∃ ρ : (Fin k → ℂ) → ℝ, Continuous ρ ∧ (∀ z, 0 ≤ ρ z) ∧
    bandSpectralFactorialIntensity (matrixLaw W L) k 1 0 =
      volume.withDensity (fun z ↦ ENNReal.ofReal (ρ z)) ∧
    ∀ a ∈ bulk δ,
      let F := expandedGinibreRescaledDensity W L ρ a
      let Q := ringGinibreSchurDividedDensity W L k a
      ExpandedGinibreQuotient F Q ∧
      bandSpectralFactorialIntensity (matrixLaw W L) k (Real.sqrt ((W*L:ℕ):ℝ)) a =
        (windowTupleMeasure volume k).withDensity (fun u ↦ ENNReal.ofReal (F u)) ∧
      ∀ u : Fin k → ℂ, (∀ j, ‖u j‖ ≤ R) →
        let E := C * (Real.sqrt ((W*L:ℕ):ℝ) / W)
        |F u - ginibreFactorialDensity u| ≤ E * squaredVandermonde u ∧
        |Q u - ginibreDividedFactorialDensity u| ≤ E

theorem expanded_ginibre_factorial_bound {δ R : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (k : ℕ) (hk : 0 < k) (hR : 0 ≤ R) :
    ∃ C > 0, ∃ η > 0, ∃ W₀ : ℕ, ∀ W L : ℕ, 3 ≤ L → W₀ ≤ W → (L:ℝ)/W ≤ η →
      ExpandedGinibreCorrelations W L k δ R C := by
  obtain ⟨M,hM⟩ := exists_continuous_ringGinibreSchurDividedDensity k
  obtain ⟨C,η,N,hC,hη,hE⟩ := exists_ringGinibreSchurDividedDensity_error_le hδ hδ' hR k hk
  refine ⟨C,hC,η,hη,max (schurFlagRegularityMinWidth k) (max M N),?_⟩
  intro W L hL hw hRatio
  have hW : schurFlagRegularityMinWidth k ≤ W := (le_max_left _ _).trans hw
  have hkw : k ≤ W := by unfold schurFlagRegularityMinWidth at hW; omega
  obtain ⟨ρ,hρ,hρ₀,hphys,hscale⟩ := expanded_ginibre_physical_density hL hW
  refine ⟨expanded_ginibre_kernel_det,expanded_ginibre_quotient k,ρ,hρ,hρ₀,hphys,?_⟩
  intro a ha
  dsimp only
  rw [hscale]
  refine ⟨expanded_ginibre_ring_quotient a (hM (by omega) hL a),
    (ringGinibreSchurDensity_is_factorialDensity (hk.trans_le hkw) (by omega) hkw a).2.2,?_⟩
  intro u hu
  have hd := hE hL (by omega) hRatio a ha u ((pi_norm_le_iff_of_nonneg hR).mpr hu)
  refine ⟨?_,hd⟩
  rw [ringGinibreSchurDensity_abs_sub_eq_vandermonde_mul_divided,mul_comm (squaredVandermonde u)]
  exact mul_le_mul_of_nonneg_right hd (sq_nonneg _)

theorem expanded_ginibre_correlations {δ : ℝ} {W L : ℕ → ℕ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hWide : Tendsto (fun n ↦ (W n:ℝ) / Real.sqrt ((W n*L n:ℕ):ℝ)) atTop atTop)
    (hL : ∀ᶠ n in atTop, 3 ≤ L n) (k : ℕ) (hk : 0 < k) (R : ℝ) (hR : 0 ≤ R) :
    ∃ C > 0, ∀ᶠ n in atTop, ExpandedGinibreCorrelations (W n) (L n) k δ R C := by
  obtain ⟨C,hC,η,hη,M,h⟩ := expanded_ginibre_factorial_bound hδ hδ' k hk hR
  have hwidth := eventually_large_ringGinibreWidth (W:=W) (L:=L) hWide
    (hL.mono fun _ hn ↦ by omega) (show 0 < M+1 by omega)
  have hscale := (tendsto_ginibreCorrelationErrorScale_zero W L hWide).eventually_le_const
    (Real.sqrt_pos.mpr hη)
  refine ⟨C,hC,?_⟩
  filter_upwards [hL,hwidth,hscale] with n hn hw hs
  rw [ginibreCorrelationErrorScale_eq_sqrt_ratio hw.1] at hs
  exact h _ _ hn ((Nat.le_succ _).trans hw.2.2) ((Real.sqrt_le_sqrt_iff hη.le).mp hs)

end NHBandPoisson
