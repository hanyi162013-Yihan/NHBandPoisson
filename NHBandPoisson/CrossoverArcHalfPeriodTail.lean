module

public import NHBandPoisson.CrossoverArcCircleHeatRegularity

/-! Away from the integer lifts the circle heat kernel is exponentially
small. Comparison with the time-one kernel is uniform on each closed arc
strictly inside the half-period threshold. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace NHBandPoisson

theorem crossoverArcCircleHeatValue_inv_le_timeOne {T x δ : ℝ} (hT : 2≤T)
    (hδ : 0≤δ) (hx : ∀ n : ℤ, δ≤|x+(n:ℝ)|) :
    crossoverArcCircleHeatValue (Real.toNNReal T⁻¹) x ≤
      Real.sqrt T*Real.exp (-(δ^2/4)*T)*crossoverArcCircleHeatValue 1 x := by
  let t := Real.toNNReal T⁻¹
  have ht : 0<T := by linarith
  have hco : (t:ℝ)=T⁻¹ := Real.coe_toNNReal _ (inv_nonneg.mpr ht.le)
  let A := Real.sqrt T*Real.exp (-(δ^2/4)*T)
  have hA : 0≤A := by dsimp [A]; positivity
  have hScale : (Real.sqrt (2*Real.pi*(t:ℝ)))⁻¹=Real.sqrt T*(Real.sqrt (2*Real.pi))⁻¹ := by
    rw [hco,Real.sqrt_mul (by positivity),Real.sqrt_inv,mul_inv_rev,inv_inv]
  rw [hco] at hScale
  have hTerm (n : ℤ) : gaussianPDF 0 t (x+n • (1:ℝ))≤ENNReal.ofReal A*gaussianPDF 0 1 (x+n • (1:ℝ)) := by
    rw [gaussianPDF,gaussianPDF,← ENNReal.ofReal_mul hA]
    apply ENNReal.ofReal_le_ofReal
    simp only [gaussianPDFReal_def,sub_zero,zsmul_eq_mul,mul_one,NNReal.coe_one,hco,hScale]
    have hSq := pow_le_pow_left₀ hδ (hx n) 2
    rw [sq_abs] at hSq
    have he : -((x+(n:ℝ))^2)/(2*T⁻¹)≤ -(δ^2/4)*T+ -((x+(n:ℝ))^2)/2 := by
      rw [show -((x+(n:ℝ))^2)/(2*T⁻¹)= -((x+(n:ℝ))^2)*T/2 by field_simp]
      nlinarith [mul_nonneg (sub_nonneg.mpr hSq) ht.le,mul_nonneg (sub_nonneg.mpr hT) (sq_nonneg (x+(n:ℝ)))]
    have hE := Real.exp_le_exp.mpr he
    rw [Real.exp_add] at hE
    dsimp only [A]
    calc
      _ ≤ (Real.sqrt T*(Real.sqrt (2*Real.pi))⁻¹)*(Real.exp (-(δ^2/4)*T)*Real.exp (-((x+(n:ℝ))^2)/2)) :=
        mul_le_mul_of_nonneg_left hE (by positivity)
      _ = _ := by ring
  let K (v : ℝ≥0) := ginibreCircleHeatKernel 1 v (x : AddCircle (1:ℝ))
  have hK : K t≤ENNReal.ofReal A*K 1 := by
    simp only [K,ginibreCircleHeatKernel,ENNReal.ofReal_one,one_mul,ginibreCircleProjectedDensity_coe,
      ginibreCirclePeriodization_eq_int_sum one_ne_zero,← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum hTerm
  have hFin : K 1≠⊤ := ginibreCircleHeatKernel_ne_top 1 zero_lt_one _
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFin) hK
  change (K t).toReal≤A*(K 1).toReal
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hA] using h

theorem exists_crossoverArcCircleHeatValue_halfPeriod_tail {d₀ : ℝ} (hd₀ : 0≤d₀) (hd : d₀<1/2) :
    ∃ C : ℝ, 0≤C ∧ ∀ {T : ℝ}, 2≤T → ∀ x∈Icc (3/2-d₀) (3/2+d₀),
      crossoverArcCircleHeatValue (Real.toNNReal T⁻¹) x ≤
        C*Real.sqrt T*Real.exp (-((1/2-d₀)^2/4)*T) := by
  let J := Icc (3/2-d₀) (3/2+d₀)
  let K := crossoverArcCircleHeatValue 1
  have hC : Continuous K := continuous_crossoverArcCircleHeatValue zero_lt_one
  have hB : BddAbove (K '' J) := (isCompact_Icc.image hC).bddAbove
  obtain ⟨C,hBound⟩ := hB
  have hK : ∀ x∈J,K x≤C := fun x hx ↦ hBound ⟨x,hx,rfl⟩
  have hJ : (3/2:ℝ)∈J := ⟨by linarith,by linarith⟩
  refine ⟨C,(crossoverArcCircleHeatValue_nonneg _ _).trans (hK _ hJ),?_⟩
  intro T hT x hx
  have hFar (n : ℤ) : 1/2-d₀≤|x+(n:ℝ)| := by
    rcases le_or_gt n (-2) with hn|hn
    · have hnr : (n:ℝ)≤ -2 := by exact_mod_cast hn
      rw [abs_of_nonpos (by linarith [hx.2])]
      linarith [hx.2]
    · have hnr : (-1:ℝ)≤(n:ℝ) := by exact_mod_cast (by omega : (-1:ℤ)≤n)
      rw [abs_of_nonneg (by linarith [hx.1])]
      linarith [hx.1]
  refine (crossoverArcCircleHeatValue_inv_le_timeOne hT (by linarith) hFar).trans ?_
  calc
    _ ≤ (Real.sqrt T*Real.exp (-((1/2-d₀)^2/4)*T))*C := mul_le_mul_of_nonneg_left (hK x hx) (by positivity)
    _ = _ := by ring

end NHBandPoisson
