module

public import NHBandPoisson.GinibreSpectralBridgeExit
public import NHBandPoisson.GinibreAngularQuarticLp

/-! Each increment of a positive-time closed heat bridge inherits
every fixed step moment with a uniform short-time constant. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators

namespace NHBandPoisson

local notation "G[" j "]" => ComplexUnitary (Fin j)
local notation "H[" j "]" => complexUnitaryHaar (Fin j)

theorem exists_ginibreSpectralHeatBridge_memLp_marginal (k : ℕ)
    {E : Type*} [NormedAddCommGroup E] :
    ∃ T D : ℝ, 0<T ∧ 0<D ∧ ∀ (τ : ℝ), 0<τ → ∀ n : ℕ, 1≤n →
      (n+1:ℝ)*τ≤T →
      ∀ (j : ℕ), 0<j → ∀ (f : G[k] → E) (v : ℝ), 0≤v →
      let η := (H[k]).withDensity (ginibreSpectralHeatKernel k τ)
      let ν := ginibreSpectralHeatBridge k τ n
      MemLp f (j:ℝ≥0∞) η → eLpNorm f (j:ℝ≥0∞) η≤ENNReal.ofReal v →
      ∀ i : Fin (n+1), MemLp (fun x ↦ f (x i)) (j:ℝ≥0∞) ν ∧
        eLpNorm (fun x ↦ f (x i)) (j:ℝ≥0∞) ν≤ENNReal.ofReal (D*v) := by
  obtain ⟨T,C,hT,hC,h⟩ := exists_ginibreSpectralHeatBridge_step_bound k
  refine ⟨T,max 1 C,hT,(zero_lt_one.trans_le (le_max_left _ _)),?_⟩
  intro τ hτ n hn hSmall j hj f v hv η ν hf hNorm i
  have hP := ginibreBridgeStep_memLp_bounds ν η ENNReal.ofReal_ne_top i
    (h τ hτ n hn hSmall i) f hf hNorm
  refine ⟨hP.1,hP.2.trans ?_⟩
  have hj' : (1:ℝ)≤(j:ℝ) := by exact_mod_cast hj
  have hJ : (1:ℝ)/(j:ℝ)≤1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hReal : C^(1/(j:ℝ))≤max 1 C := by
    calc
      _ ≤ (max 1 C)^(1/(j:ℝ)) := Real.rpow_le_rpow hC.le (le_max_right _ _) (by positivity)
      _ ≤ _ := Real.rpow_le_self_of_one_le (le_max_left _ _) hJ
  rw [ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_natCast,
    ENNReal.ofReal_rpow_of_nonneg hC.le (by positivity),← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hReal hv)

theorem eLpNorm_ginibre_norm_pow_two_two {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {f : Ω → E} (hf : AEStronglyMeasurable f μ) :
    eLpNorm (fun x ↦ ‖f x‖^(2:ℕ)) 2 μ = (eLpNorm f 4 μ)^2 := by
  have h := eLpNorm_norm_rpow (p:=2) f hf (show (0:ℝ)<2 by norm_num)
  rw [show (2:ℝ≥0∞)*ENNReal.ofReal 2=4 by norm_num] at h
  simpa only [← Real.rpow_natCast,← ENNReal.rpow_natCast,Nat.cast_ofNat] using h

theorem memLp_and_eLpNorm_ginibreAngularRemainder_le
    {I Ω E : Type*} [Fintype I] [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} (z : I → Ω → E)
    (hz₄ : ∀ i, MemLp (z i) 4 μ) (hz₈ : ∀ i, MemLp (z i) 8 μ)
    {v w W B : ℝ} (hv : 0≤v) (hw : 0≤w) (hW : 0≤W) (hB : 0≤B)
    (h4 : ∀ i, eLpNorm (z i) 4 μ≤ENNReal.ofReal v)
    (h8 : ∀ i, eLpNorm (z i) 8 μ≤ENNReal.ofReal w)
    {R : Ω → ℝ} (hR : AEStronglyMeasurable R μ)
    (hPoint : ∀ᵐ x ∂μ, |R x|≤B*(W*(∑ i, ‖z i x‖^4)+∑ i, ‖z i x‖^2)) :
    MemLp R 2 μ ∧ eLpNorm R 2 μ≤ENNReal.ofReal (B*(Fintype.card I:ℝ)*(W*w^4+v^2)) := by
  let Q (i : I) (x : Ω) := ‖z i x‖^2
  let F (i : I) (x : Ω) := ‖z i x‖^4
  have hQ (i : I) : eLpNorm (Q i) 2 μ≤ENNReal.ofReal (v^2) := by
    rw [eLpNorm_ginibre_norm_pow_two_two (hz₄ i).aestronglyMeasurable,ENNReal.ofReal_pow hv]
    exact pow_le_pow_left' (h4 i) _
  have hF (i : I) : eLpNorm (F i) 2 μ≤ENNReal.ofReal (w^4) := by
    rw [eLpNorm_ginibre_norm_pow_four_two (hz₈ i).aestronglyMeasurable,ENNReal.ofReal_pow hw]
    exact pow_le_pow_left' (h8 i) _
  have hBound : eLpNorm R 2 μ≤ENNReal.ofReal B*
      (ENNReal.ofReal W*∑ i : I, ENNReal.ofReal (w^4)+∑ i : I, ENNReal.ofReal (v^2)) := by
    let Y := B • (W • (∑ i, F i)+(∑ i, Q i))
    have he : ∀ᵐ x ∂μ, ‖R x‖≤Y x := hPoint.mono (fun x hx ↦ by
      simpa only [Y,F,Q,Pi.smul_apply,Pi.add_apply,Finset.sum_apply,smul_eq_mul,Real.norm_eq_abs] using hx)
    have hh := eLpNorm_mono_ae_real (p:=2) hR he
    rw [eLpNorm_const_smul,← ofReal_norm,Real.norm_of_nonneg hB] at hh
    refine hh.trans (mul_le_mul' le_rfl ?_)
    have ht := eLpNorm_add_le (μ:=μ) (f:=W • (∑ i, F i)) (g:=∑ i, Q i)
      (show (1:ℝ≥0∞)≤2 by norm_num)
    rw [eLpNorm_const_smul,← ofReal_norm,Real.norm_of_nonneg hW] at ht
    apply ht.trans
    exact add_le_add (mul_le_mul' le_rfl ((eLpNorm_sum_le (by norm_num)).trans
      (Finset.sum_le_sum (fun i _ ↦ hF i))))
      ((eLpNorm_sum_le (by norm_num)).trans (Finset.sum_le_sum (fun i _ ↦ hQ i)))
  have h : eLpNorm R 2 μ≤ENNReal.ofReal (B*(Fintype.card I:ℝ)*(W*w^4+v^2)) :=
    hBound.trans_eq (by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← ENNReal.ofReal_natCast]
      rw [← ENNReal.ofReal_mul (by positivity : 0≤(Fintype.card I:ℝ)),
        ← ENNReal.ofReal_mul (by positivity : 0≤(Fintype.card I:ℝ)),
        ← ENNReal.ofReal_mul hW,← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul hB]
      congr 1
      ring)
  exact ⟨h.trans_lt ENNReal.ofReal_lt_top,h⟩

end NHBandPoisson
