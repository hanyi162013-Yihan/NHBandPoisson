module

public import NHBandPoisson.UnitIntervalHyperbolicProduct

/-! The Euler sine product at a real argument controls positive
exponential moments of the bridge energy. -/

@[expose] public noncomputable section

open Filter Function
open scoped Topology BigOperators

namespace NHBandPoisson

theorem tendsto_unitIntervalSineFrequency_real_product (x : ℝ) (hx : 0 < x) :
    Tendsto (fun n : ℕ ↦ ∏ k ∈ Finset.range n, (1-x^2/(unitIntervalSineFrequency k)^2))
      atTop (𝓝 (Real.sin x/x)) := by
  let z : ℂ := ((x/Real.pi:ℝ):ℂ)
  have hπ : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hz : z ≠ 0 := Complex.ofReal_ne_zero.mpr (div_ne_zero hx.ne' Real.pi_ne_zero)
  have hX : (Real.pi:ℂ)*z = (x:ℂ) := by
    unfold z
    rw [Complex.ofReal_div]
    field_simp [hπ]
  have hLim : Complex.sin ((Real.pi:ℂ)*z)/((Real.pi:ℂ)*z) =
      ((Real.sin x/x:ℝ):ℂ) := by
    rw [hX,← Complex.ofReal_sin,Complex.ofReal_div]
  have hTerm (k : ℕ) :
      ((1-x^2/(unitIntervalSineFrequency k)^2:ℝ):ℂ) = 1+sineTerm z k := by
    have hk : ((k:ℂ)+1) ≠ 0 := by
      exact_mod_cast (Nat.cast_add_one_ne_zero (R:=ℝ) k)
    simp only [Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_div,Complex.ofReal_pow,
      unitIntervalSineFrequency,Complex.ofReal_mul,Complex.ofReal_natCast,sineTerm,z,mul_pow]
    field_simp [hπ,hk]
    ring
  have hProd (n : ℕ) :
      ((∏ k ∈ Finset.range n, (1-x^2/(unitIntervalSineFrequency k)^2):ℝ):ℂ) =
        ∏ k ∈ Finset.range n, (1+sineTerm z k) := by
    rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun k _ ↦ hTerm k
  have h := tendsto_euler_sin_prod' hz
  rw [hLim] at h
  have h' := (Complex.continuous_re.tendsto _).comp h
  have h'' := h'.congr fun n ↦ congrArg Complex.re (hProd n).symm
  simpa only [Complex.ofReal_re,Function.comp_def] using h''

end NHBandPoisson
