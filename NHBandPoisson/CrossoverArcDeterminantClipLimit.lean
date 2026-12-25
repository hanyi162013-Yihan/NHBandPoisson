module

public import NHBandPoisson.CrossoverArcBoundedDeterminantTest
public import NHBandPoisson.CrossoverArcBridgeMeshMoment

/-! Sending the determinant clipping radius to infinity recovers the
short-arc moment from its bounded winding tests. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology BoundedContinuousFunction NNReal ComplexConjugate

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

theorem tendsto_integral_crossoverArcDeterminantClip {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {G : X→ℂ} (hG : Integrable G μ)
    (R : ℕ→ℝ) (hR : ∀ n,0<R n) (hRTop : Tendsto R atTop atTop) :
    Tendsto (fun n ↦ ∫ x,crossoverArcBoundedDeterminantTest (R n) (hR n) (G x) ∂μ)
      atTop (𝓝 (∫ x,G x ∂μ)) := by
  let F (n : ℕ) := crossoverArcDeterminantClip (R n) ∘ G
  have hM (n : ℕ) : AEStronglyMeasurable (F n) μ :=
    (continuous_crossoverArcDeterminantClip (hR n)).comp_aestronglyMeasurable hG.aestronglyMeasurable
  have hB (n : ℕ) : ∀ᵐ x ∂μ, ‖F n x‖≤‖G x‖ :=
    Eventually.of_forall (fun x ↦ (norm_crossoverArcDeterminantClip_le (hR n) (G x)).2)
  have hPt : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop (𝓝 (G x)) := by
    apply Eventually.of_forall
    intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [hRTop.eventually_ge_atTop ‖G x‖] with n hn
    exact (crossoverArcDeterminantClip_eq_self (hR n) hn).symm
  exact tendsto_integral_of_dominated_convergence (fun x ↦ ‖G x‖) hM hG.norm hB hPt

theorem tendsto_crossoverArcRankOneClippedCausalSecondMoment {T : ℝ≥0} (hT : 0<T)
    {d : ℝ} (hd : 0≤d) (hd₁ : d≤1) (w : ℂ)
    (R : ℕ→ℝ) (hR : ∀ n,0<R n) (hRTop : Tendsto R atTop atTop) :
    let μ := (crossoverBrownianBridgePathLaw (T:ℝ) : Measure P)
    let r := (Real.sqrt (T:ℝ):ℂ)*w
    let s := (Real.sqrt (T:ℝ):ℂ)*conj w
    Tendsto (fun n ↦ Complex.exp ((d*‖w‖^2:ℝ):ℂ)*
      ∑' m : ℤ,(crossoverGaussianWindingWeight T m:ℂ)*((-1:ℂ)^m*
        ∫ f,crossoverArcBoundedDeterminantTest (R n) (hR n) (crossoverArcBridgeResponse r s d m f)
          ∂μ.prod μ)) atTop
      (𝓝 (crossoverArcShortArcSecondMoment (crossoverArcCircleHeatValue T⁻¹) T d (‖w‖^2):ℂ)) := by
  intro μ r s
  have hT' : 0<(T:ℝ) := by exact_mod_cast hT
  have hSq : (Real.sqrt (T:ℝ):ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.mpr hT').ne'
  have hCouple : r*s≠0 ∨ (r=0 ∧ s=0) := by
    by_cases hw : w=0
    · exact Or.inr (by simp [r,s,hw])
    · exact Or.inl (mul_ne_zero (mul_ne_zero hSq hw)
        (mul_ne_zero hSq ((map_ne_zero (starRingEnd ℂ)).mpr hw)))
  let K := ‖(r*s)⁻¹‖*(2*Real.exp ((T:ℝ)/8)*Real.exp (1+‖r*s‖)+Real.exp ‖r*s‖+1)
  let C := max K (Real.exp ((T:ℝ)/8))
  let G (m : ℤ) := crossoverArcBridgeResponse r s d m
  have hC : 0≤C := (Real.exp_nonneg _).trans (le_max_right _ _)
  have hG (m : ℤ) : MemLp (G m) 1 (μ.prod μ) ∧ lpNorm (G m) 1 (μ.prod μ)≤C := by
    rcases hCouple with hrs | ⟨hr,hs⟩
    · have hB := memLp_and_lpNorm_crossoverArcBridgeResponse_nat_le hT'.le r s hrs d m 1 le_rfl
      exact ⟨by simpa only [Nat.cast_one] using hB.1,
        (by simpa only [Nat.cast_one,mul_one] using hB.2 : lpNorm (G m) 1 (μ.prod μ)≤K).trans
          (le_max_left _ _)⟩
    · have hB := memLp_and_lpNorm_crossoverArcBridgeResponse_zero_nat_le hT'.le d m 1 le_rfl
      exact ⟨by simpa only [G,hr,hs,Nat.cast_one] using hB.1,
        (by simpa only [G,hr,hs,Nat.cast_one,mul_one] using hB.2 :
          lpNorm (G m) 1 (μ.prod μ)≤Real.exp ((T:ℝ)/8)).trans (le_max_right _ _)⟩
  let A (n : ℕ) (m : ℤ) := ∫ f,crossoverArcBoundedDeterminantTest (R n) (hR n) (G m f) ∂μ.prod μ
  let B (m : ℤ) := ∫ f,G m f ∂μ.prod μ
  have hSigned (m : ℤ) : Tendsto (fun n ↦ (-1:ℂ)^m*A n m) atTop (𝓝 ((-1:ℂ)^m*B m)) :=
    (tendsto_integral_crossoverArcDeterminantClip (memLp_one_iff_integrable.mp (hG m).1)
      R hR hRTop).const_mul _
  have hBound (n : ℕ) (m : ℤ) : ‖(-1:ℂ)^m*A n m‖≤C := by
    rw [norm_mul,norm_zpow,norm_neg,norm_one,one_zpow,one_mul]
    have h0 := memLp_one_iff_integrable.mp (hG m).1
    calc
      ‖A n m‖ ≤ ∫ f,‖G m f‖ ∂μ.prod μ :=
        norm_integral_le_of_norm_le h0.norm (Eventually.of_forall
          (fun f ↦ (norm_crossoverArcDeterminantClip_le (hR n) (G m f)).2))
      _ = lpNorm (G m) 1 (μ.prod μ) := (lpNorm_one_eq_integral_norm h0.aestronglyMeasurable).symm
      _ ≤ C := (hG m).2
  have hSum := tendsto_crossoverGaussianWindingWeightedSum (fun _ ↦ (T:ℝ)) hT'
    tendsto_const_nhds _ _ hSigned hC (Eventually.of_forall hBound)
  have hTerm (m : ℤ) : (crossoverGaussianWindingWeight T m:ℂ)*((-1:ℂ)^m*B m)=
      ∫ f,(-1:ℂ)^m*(Complex.exp (-2*(Real.pi:ℂ)^2*(m:ℂ)^2/(T:ℂ))*G m f) ∂μ.prod μ := by
    rw [integral_const_mul,integral_const_mul,crossoverArcGaussianWindingWeight_ofReal,mul_left_comm]
  rw [← crossoverArcRankOneCausalSecondMoment_eq_shortArcSeries hT hd hd₁ w]
  simpa only [hTerm,crossoverArcRankOneCausalSecondMoment,A,B,G,μ,r,s] using
    hSum.const_mul (Complex.exp ((d*‖w‖^2:ℝ):ℂ))

end NHBandPoisson
