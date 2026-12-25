module

public import NHBandPoisson.CrossoverBulkWishartLinearMoment
public import NHBandPoisson.CrossoverBulkSignedScalarDeterminant
public import NHBandPoisson.CrossoverRankOneFlatInverseLimit

/-! The actual linear radial trace has a real coefficient from the
flat inverse. Its exponential expectation is consequently a Gaussian
factor at a moving bulk energy. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Filter
open scoped Topology ENNReal ComplexOrder Fin.CommRing Fin.IntCast

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "N" => Matrix J J ℂ

def crossoverBulkPhysicalRadialWeight (l k : ℕ) (a : ℂ) : ℝ :=
  (k:ℝ)*((ginibreFlatAugmentedSiteEdge (l+1) a)⁻¹ (.inl 0) (.inl 0)).re

private theorem crossoverBulkFlatInverse_inl_diag_im (a : ℂ) (ha : ‖a‖^2<1) (i : J) :
    ((ginibreFlatAugmentedSiteEdge (l+1) a)⁻¹ (.inl i) (.inl i)).im=0 := by
  let q := ‖a‖^2
  let r := 1-q
  let Θ := ginibreFlatEdgeTheta (l+1)
  let P := (ginibreFlatEdgeSchur (l+1) q)⁻¹
  let A : N := ((r:ℂ)⁻¹ • 1)-((q:ℂ)/(r:ℂ)^2) • (Θ*P*Θᴴ)
  have hP : P.IsHermitian := (posDef_ginibreFlatEdgeSchur (l+1) (sq_nonneg ‖a‖) ha).isHermitian.inv
  have hA : A.IsHermitian := by
    unfold A
    rw [← Complex.ofReal_inv,← Complex.ofReal_pow,← Complex.ofReal_div]
    exact (Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint])).sub
      ((Matrix.isHermitian_mul_mul_conjTranspose Θ hP).smul (by simp [IsSelfAdjoint]))
  have hEntry : (ginibreFlatAugmentedSiteEdge (l+1) a)⁻¹ (.inl i) (.inl i)=A i i := by
    rw [crossoverRankOneFlatAugmentedInverse_eq a ha]
    rfl
  rw [hEntry]
  have h := congrArg (fun B : N ↦ (B i i).im) hA.eq
  change (star (A i i)).im=(A i i).im at h
  rw [Complex.star_def,Complex.conj_im] at h
  linarith

theorem crossoverBulkShiftedScalarFirstTrace_eq_radialWeight_mul (a : ℂ) (ha : ‖a‖^2<1)
    (S : J→Matrix (Fin (k+1)) (Fin (k+1)) ℂ) (hS : ∀ i,(S i).IsHermitian) :
    crossoverBulkShiftedScalarFirstTrace a S=
      ((crossoverBulkPhysicalRadialWeight l (k+1) a*ginibreWishartFieldCenteredTrace S:ℝ):ℂ) := by
  let c := (ginibreFlatAugmentedSiteEdge (l+1) a)⁻¹ (.inl 0) (.inl 0)
  have hc : c=(c.re:ℂ) := by
    apply Complex.ext
    · exact (Complex.ofReal_re _).symm
    · rw [Complex.ofReal_im]
      exact crossoverBulkFlatInverse_inl_diag_im a ha 0
  have hTrace (i : J) : (S i-1).trace=(ginibreWishartCenteredTrace (S i):ℂ) := by
    apply Complex.ext
    · simp [ginibreWishartCenteredTrace,Matrix.trace_sub,Complex.sub_re]
    · rw [Complex.ofReal_im]
      exact ginibreHermitian_trace_im_eq_zero _ ((hS i).sub Matrix.isHermitian_one)
  change ((k+1:ℂ)*c)*(∑ i,(S i-1).trace)=_
  rw [hc]
  simp only [hTrace,Complex.ofReal_sum,Complex.ofReal_add,Complex.ofReal_mul,
    crossoverBulkPhysicalRadialWeight,Nat.cast_add,Nat.cast_one,Complex.ofReal_one,
    Complex.ofReal_natCast,ginibreWishartFieldCenteredTrace,c]

theorem tendsto_crossoverBulkPhysicalRadialWeight {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (k : ℕ)
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀)) (hA : δ≤1-‖a₀‖^2)
    (hBulk : ∀ᶠ n in atTop,δ≤1-‖a n‖^2) (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) :
    Tendsto (fun n ↦ crossoverBulkPhysicalRadialWeight (l n) k (a n)) atTop
      (𝓝 ((k:ℝ)*(crossoverRankOneInfiniteFlatAugmentedInverse a₀ true true 0).re)) := by
  have h := tendsto_crossoverRankOneFlatAugmentedInverse_int_lag hδ hδ₁ a a₀ ha hA hBulk
    l hl (fun _ ↦ 0) true true 0
  have hZero (n : ℕ) : (0:Fin (l n+1))+((0:ℤ):Fin (l n+1))=0 := by simp
  simpa only [crossoverBulkPhysicalRadialWeight,hZero,Function.comp_apply,ginibreSiteEdgeLabel,ite_true] using
    ((Complex.continuous_re.continuousAt.tendsto.comp h).const_mul (k:ℝ))

theorem tendsto_toReal_lintegral_exp_crossoverBulkShiftedScalarFirstTrace
    {k : ℕ} {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1)
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀)) (hA : δ≤1-‖a₀‖^2)
    (hBulk : ∀ᶠ n in atTop,δ≤1-‖a n‖^2)
    (l W : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hW : Tendsto W atTop atTop)
    {τ : ℝ} (hAspect : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/W n) atTop (𝓝 τ)) (s : ℝ) :
    let μ (n : ℕ) := Measure.pi (fun _ : Fin (l n+1) ↦ ginibreScaledWishartLaw (W n) (W n) (k+1))
    let c₀ := (k+1:ℝ)*(crossoverRankOneInfiniteFlatAugmentedInverse a₀ true true 0).re
    Tendsto (fun n ↦ (∫⁻ S,ENNReal.ofReal
      (Real.exp (s*(crossoverBulkShiftedScalarFirstTrace (a n) S).re)) ∂μ n).toReal)
      atTop (𝓝 (Real.exp (τ*(k+1:ℝ)*(s*c₀)^2/2))) := by
  intro μ c₀
  let c (n : ℕ) := crossoverBulkPhysicalRadialWeight (l n) (k+1) (a n)
  have hc : Tendsto (fun n ↦ s*c n) atTop (𝓝 (s*c₀)) := by
    simpa only [c,c₀,Nat.cast_add,Nat.cast_one] using
      (tendsto_crossoverBulkPhysicalRadialWeight hδ hδ₁ (k+1) a a₀ ha hA hBulk l hl).const_mul s
  have h := tendsto_toReal_lintegral_exp_ginibreWishartFieldCenteredTrace (k:=k+1) (by omega)
    (fun n ↦ l n+1) W hW hAspect (fun n ↦ s*c n) hc
  simp only [Nat.cast_add,Nat.cast_one] at h
  refine h.congr' ?_
  filter_upwards [hBulk] with n hn
  have ha' : ‖a n‖^2<1 := by linarith
  have hHerm : ∀ᵐ S ∂μ n,∀ i,(S i).IsHermitian := by
    rw [ae_all_iff]
    intro i
    letI : IsProbabilityMeasure (ginibreScaledWishartLaw (W n) (W n) (k+1)) :=
      (Measure.isProbabilityMeasure_map_iff (μ:=complexWishartLaw (W n) (k+1))
        ((continuous_id.const_smul ((W n:ℝ)⁻¹)).measurable.aemeasurable)).mpr inferInstance
    letI : ∀ i : Fin (l n+1), IsProbabilityMeasure
        ((fun _ : Fin (l n+1) ↦ ginibreScaledWishartLaw (W n) (W n) (k+1)) i) :=
      fun _ ↦ inferInstanceAs (IsProbabilityMeasure (ginibreScaledWishartLaw (W n) (W n) (k+1)))
    have h := measurePreserving_eval (μ:=fun _ : Fin (l n+1) ↦ ginibreScaledWishartLaw (W n) (W n) (k+1)) i
    exact h.quasiMeasurePreserving.ae (ae_ginibreScaledWishartLaw_isHermitian (W n) (W n) (k+1))
  congr 1
  apply lintegral_congr_ae
  filter_upwards [hHerm] with S hS
  rw [crossoverBulkShiftedScalarFirstTrace_eq_radialWeight_mul (a n) ha' S hS,Complex.ofReal_re]
  unfold c
  rw [mul_assoc]

end NHBandPoisson
