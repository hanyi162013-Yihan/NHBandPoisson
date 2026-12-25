module

public import NHBandPoisson.GinibreRadialAngularSuppression
public import NHBandPoisson.SchurFlagRingSpecialBound
public import NHBandPoisson.GinibreWeightedRadialTail
public import NHBandPoisson.GinibreWishartAlignedField
public import NHBandPoisson.GinibreCayleyMetricBounds

/-! The ordinary and special factors admit a product envelope across the radial charts. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped BigOperators ENNReal ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k l n m : ℕ}
local notation "F" => Fin k
local notation "J" => Fin (l+1)
local notation "M" => Matrix F F ℂ
local notation "I" => J × F
local notation "P" => Fin (k*l)
local notation "R" => F ⊕ Fin m

def ginibreRingRadialAngularRate (k : ℕ) (δ qMax : ℝ) : ℝ :=
  (δ/(δ+qMax))^k*Real.exp (-(8*(k:ℝ)^2)/18)/18

def ginibreRingOrdinaryRedistributedFactor (z : F → ℂ) (X : J → M)
    (Y : J → ComplexUnitary F) (i : J) : ℂ :=
  (ginibreFormalOrdinaryMatrix (RingHom.id ℂ) z (fun j ↦ ginibreRingOrdinaryWeight j i) i
      (fun j ↦ X j*(Y j).val) (fun j ↦ (Y j).valᴴ)).det

theorem norm_ginibreRingOrdinaryRedistributedFactor_pow_le (hL : 3 ≤ l+1)
    (n : ℕ) (z : F → ℂ) (X : J → M) (Y : J → ComplexUnitary F) (i : J)
    (hX : (X i).PosSemidef)
    {e δ qMax c : ℝ} (he : 0 ≤ e) (hz : ∀ a, ‖z a‖ ≤ e) (hδ : 0 < δ)
    (heq : e^2 ≤ qMax) (hc : 0 ≤ c) (hc' : c ≤ ginibreRingRadialAngularRate k δ qMax) :
    let r := (X i+((e^2:ℝ):ℂ) • (1:M)).det.re
    let a := Real.exp (c*(n:ℝ)*(8*(k:ℝ)^2))
    let g := ginibreRingAngularGap Y i
    ‖ginibreRingOrdinaryRedistributedFactor z X Y i‖^n ≤
      r^n*Real.exp (-c*(n:ℝ)*g) *
        (by classical exact if (X i-(δ:ℂ) • (1:M)).PosSemidef then 1 else a) := by
  classical
  intro r a g
  have hg : 0 ≤ g := (ginibreRingAngularGap_range Y i).1
  have hv : g ≤ 8*(k:ℝ)^2 := (ginibreRingAngularGap_range Y i).2
  have hn : 0 ≤ (n:ℝ) := by positivity
  have hr : 0 ≤ r := (Complex.nonneg_iff.mp (hX.add
    (Matrix.PosSemidef.one.smul (Complex.nonneg_iff.mpr ⟨sq_nonneg e,rfl⟩))).det_nonneg).1
  by_cases hR : (X i-(δ:ℂ) • (1:M)).PosSemidef
  · rw [ite_eq_left hR,mul_one]
    have h := ginibreRingOrdinary_pow_le_aligned_mul_exp_on_cone hL n z X Y i hX he hz hδ heq hR
    change ‖ginibreRingOrdinaryRedistributedFactor z X Y i‖^n ≤
      r^n*Real.exp (-(ginibreRingRadialAngularRate k δ qMax)*(n:ℝ)*g) at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr _))
    apply Real.exp_le_exp.mpr
    have h₁ := mul_le_mul_of_nonneg_right hc' (mul_nonneg hn hg)
    nlinarith only [h₁]
  · rw [ite_eq_right hR]
    have h := norm_det_ginibreRingOrdinary_redistributed_le hL z X Y i hX he hz
    have hed : Real.exp (-g/18) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith only [hg])
    have hd : 0 ≤ (1-Real.exp (-g/18))*(X i).det.re :=
      mul_nonneg (sub_nonneg.mpr hed) (Complex.nonneg_iff.mp hX.det_nonneg).1
    have hF : ‖ginibreRingOrdinaryRedistributedFactor z X Y i‖ ≤ r :=
      h.trans (sub_le_self r hd)
    refine (pow_le_pow_left₀ (norm_nonneg _) hF n).trans ?_
    unfold a
    rw [mul_assoc,← Real.exp_add]
    apply le_mul_of_one_le_right (pow_nonneg hr _)
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have h₁ := mul_le_mul_of_nonneg_left hv (mul_nonneg hc hn)
    nlinarith only [h₁]

def ginibreRingSpecialEnvelopeBase (k : ℕ) : ℝ :=
  3+(k:ℝ)*(1+(k:ℝ))^2

def ginibreRingSpecialDimension (k l : ℕ) : ℕ :=
  2*((k*l)*k)

/-- The special factor has an explicit polynomial envelope in the radial field norm. -/
theorem norm_det_ginibreRingSpecial_polynomial_le (hL : 3 ≤ l+1) (hk : 0 < k)
    (d : R ≃ Site (k+n) (l+1)) (u : ComplexUnitary R)
    (Q : Matrix I F ℂ) (U : Matrix I P ℂ) (B : J → M)
    (hU : Uᴴ*U=1)
    (hB : ∀ i, (B i).PosDef ∧ B i*B i = schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i ∧
      ∀ a b, Q (i,a) b = B i a b)
    (z : F → ℂ) (A : M) (X : J → M) (Y : J → ComplexUnitary F)
    (hz : ∀ a, ‖z a‖ ≤ 1) :
    let D := ginibreProjectedFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q U A
    let E (i : J) := Uᴴ*ginibreRingAmplitudeBlock i*U
    let C (i : J) := flagComplementCovariance (ginibreRingAmplitudeActive i) Q U
    let α := schurFlagRingSchurCost d (schurFlagUnitaryColumns u) A
    ‖(ginibreFormalSpecialMatrix (RingHom.id ℂ) D z E C
      (fun i ↦ X i*(Y i).val) (fun i ↦ (Y i).valᴴ)).det‖ ≤
      ginibreRingSpecialEnvelopeBase k^(ginibreRingSpecialDimension k l) *
        (1+‖X‖)^(2*ginibreRingSpecialDimension k l)*Real.exp (4*(k:ℝ)*((1/3)*α)) := by
  intro D E C α
  let d₀ := ginibreRingSpecialDimension k l
  let b₀ := ginibreRingSpecialEnvelopeBase k
  have hb₀ : 1 ≤ b₀ := by
    have h : 0 ≤ (k:ℝ)*(1+(k:ℝ))^2 := by positivity
    unfold b₀ ginibreRingSpecialEnvelopeBase
    linarith
  have hα : 0 ≤ α := by
    have hCov (i : J) := ginibreRingAmplitudeActive_gram_posDef hL d u Q B hB i
    change 0 ≤ schurFlagRingSchurCost d (schurFlagUnitaryColumns u) A
    rw [← ginibreRingFlagMeanCost_eq_schurCost d u Q B hB,ginibreFlagMeanCost]
    apply Finset.sum_nonneg
    intro i _
    have hGram : (Qᴴ*ginibreRingAmplitudeBlock i*Q).PosSemidef := by
      rw [ginibreRingAmplitudeBlock_gram]
      exact Matrix.posSemidef_conjTranspose_mul_self _
    exact (Complex.nonneg_iff.mp (trace_mul_nonneg_of_posSemidef_ginibre
      _ _ (hGram.conjTranspose_mul_mul_same A) (hCov i).posSemidef.inv)).1
  have h := norm_det_sq_ginibreRingSpecial_redistributed_le hL hk d u Q U B hU hB z A X Y
    (norm_nonneg X) hz (fun i ↦ norm_le_pi_norm X i)
  have h1 : 1+(k:ℝ)*‖X‖ ≤ (1+(k:ℝ))*(1+‖X‖) := by
    nlinarith only [show 0 ≤ (k:ℝ) by positivity,norm_nonneg X]
  have h2 : 1+2*(1:ℝ)^2+(k:ℝ)*(1+(k:ℝ)*‖X‖)^2 ≤ b₀*(1+‖X‖)^2 := by
    have hSq := pow_le_pow_left₀ (show 0 ≤ 1+(k:ℝ)*‖X‖ by positivity) h1 2
    have hM := mul_le_mul_of_nonneg_left hSq (show 0 ≤ (k:ℝ) by positivity)
    rw [mul_pow] at hM
    have hO := pow_le_pow_left₀ (show 0 ≤ (1:ℝ) by norm_num)
      (show 1 ≤ 1+‖X‖ by linarith [norm_nonneg X]) 2
    unfold b₀ ginibreRingSpecialEnvelopeBase
    nlinarith only [hM,hO]
  have h3 := (pow_le_pow_left₀ (show 0 ≤ 1+2*(1:ℝ)^2+(k:ℝ)*(1+(k:ℝ)*‖X‖)^2 by positivity) h2 d₀)
  rw [mul_pow,← pow_mul] at h3
  have h4 := h.trans (mul_le_mul_of_nonneg_right h3 (Real.exp_nonneg _))
  let a₀ : ℝ := b₀^d₀*(1+‖X‖)^(2*d₀)*Real.exp (4*(k:ℝ)*((1/3)*α))
  have ha₀ : 1 ≤ a₀ := by
    have hE : 1 ≤ Real.exp (4*(k:ℝ)*((1/3)*α)) := Real.one_le_exp (by positivity)
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb₀)
        (one_le_pow₀ (by linarith [norm_nonneg X]))) hE
  by_cases hOne : ‖(ginibreFormalSpecialMatrix (RingHom.id ℂ) D z E C
    (fun i ↦ X i*(Y i).val) (fun i ↦ (Y i).valᴴ)).det‖ ≤ 1
  · exact hOne.trans ha₀
  · have hs := le_of_lt (lt_of_not_ge hOne)
    exact (le_self_pow₀ hs (by decide : (2:ℕ) ≠ 0)).trans h4

def ginibreRingSpecialEnvelopeScale (k l : ℕ) (q α : ℝ) : ℝ :=
  ginibreRingSpecialEnvelopeBase k^(ginibreRingSpecialDimension k l) *
    (1+q)^(2*ginibreRingSpecialDimension k l)*Real.exp (4*(k:ℝ)*((1/3)*α))

def ginibreRingRedistributedIntegrand (z : F → ℂ) (A : M)
    (Q : Matrix I F ℂ) (U : Matrix I P ℂ) (X : J → M) (Y : J → ComplexUnitary F) (n : ℕ) : ℂ :=
  ginibreFormalFactoredDeterminant (RingHom.id ℂ)
    (ginibreProjectedFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q U A) z
    (fun i ↦ Uᴴ*ginibreRingAmplitudeBlock i*U)
    (fun i ↦ flagComplementCovariance (ginibreRingAmplitudeActive i) Q U) ginibreRingOrdinaryWeight n
    (fun i ↦ X i*(Y i).val) (fun i ↦ (Y i).valᴴ)

set_option maxHeartbeats 3600000 in
/-- The pointwise envelope separates the shifted radial mark, the aligned weight, and the angular loss. -/
theorem ofReal_norm_ginibreRingRedistributedIntegrand_le (hL : 3 ≤ l+1) (hk : 0 < k)
    (d : R ≃ Site (k+n) (l+1)) (u : ComplexUnitary R)
    (Q : Matrix I F ℂ) (U : Matrix I P ℂ) (B : J → M) (hU : Uᴴ*U=1)
    (hB : ∀ i, (B i).PosDef ∧ B i*B i = schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i ∧
      ∀ a b, Q (i,a) b = B i a b)
    (z : F → ℂ) (A : M) (X : J → M) (Y : J → ComplexUnitary F) (hX : ∀ i, (X i).PosSemidef)
    {e δ qMax c : ℝ} (he : 0 ≤ e) (he₁ : e ≤ 1) (hz : ∀ a, ‖z a‖ ≤ e) (hδ : 0 < δ)
    (heq : e^2 ≤ qMax) (hc : 0 ≤ c) (hc' : c ≤ ginibreRingRadialAngularRate k δ qMax) :
    let q := e^2
    let S (i : J) := X i+(q:ℂ) • (1:M)
    let p := 2*ginibreRingSpecialDimension k l
    let α := schurFlagRingSchurCost d (schurFlagUnitaryColumns u) A
    let a := ENNReal.ofReal (Real.exp (c*(n:ℝ)*(8*(k:ℝ)^2)))
    ENNReal.ofReal ‖ginibreRingRedistributedIntegrand z A Q U X Y n‖ ≤
      ENNReal.ofReal (ginibreRingSpecialEnvelopeScale k l q α) *
      ENNReal.ofReal ((1+‖S‖)^p) * (∏ i, ginibreAlignedWishartWeight q n (X i)) *
      ENNReal.ofReal (Real.exp (-c*(n:ℝ)*(∑ i, ginibreRingAngularGap Y i))) *
      ∏ i, ginibreFailureWeight (ginibreWishartRadialFailure (q+δ)) a (S i) := by
  classical
  intro q S p α a
  let D := ginibreProjectedFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q U A
  let E (i : J) := Uᴴ*ginibreRingAmplitudeBlock i*U
  let C (i : J) := flagComplementCovariance (ginibreRingAmplitudeActive i) Q U
  let f := (ginibreFormalSpecialMatrix (RingHom.id ℂ) D z E C
      (fun i ↦ X i*(Y i).val) (fun i ↦ (Y i).valᴴ)).det
  let w (i : J) := ginibreAlignedWishartWeight q n (X i)
  let g (i : J) := ENNReal.ofReal (Real.exp (-c*(n:ℝ)*ginibreRingAngularGap Y i))
  let b (i : J) := ginibreFailureWeight (ginibreWishartRadialFailure (q+δ)) a (S i)
  let s₀ := ginibreRingSpecialEnvelopeScale k l q α
  have hq : 0 ≤ q := sq_nonneg _
  have hX' : ‖X‖ ≤ ‖S‖+q := by
    apply (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _) hq)).mpr
    intro i
    have he : X i = S i-(q:ℂ) • (1:M) := (add_sub_cancel_right _ _).symm
    calc
      _ ≤ ‖S i‖+‖(q:ℂ) • (1:M)‖ := he ▸ norm_sub_le _ _
      _ ≤ _ := by
        rw [norm_smul,Complex.norm_of_nonneg hq]
        exact add_le_add (norm_le_pi_norm S i) (mul_le_of_le_one_right hq norm_matrix_one_entrywise_le)
  have hNorm : 1+‖X‖ ≤ (1+q)*(1+‖S‖) := by
    have hs := mul_nonneg hq (norm_nonneg S)
    nlinarith only [hX',hs]
  have hSpecial : ‖f‖ ≤ s₀*(1+‖S‖)^p := by
    have h := norm_det_ginibreRingSpecial_polynomial_le hL hk d u Q U B hU hB z A X Y
      (fun i ↦ (hz i).trans he₁)
    change ‖f‖ ≤ ginibreRingSpecialEnvelopeBase k^(ginibreRingSpecialDimension k l) *
      (1+‖X‖)^p*Real.exp (4*(k:ℝ)*((1/3)*α)) at h
    have hBase : 0 ≤ ginibreRingSpecialEnvelopeBase k := by
      unfold ginibreRingSpecialEnvelopeBase
      positivity
    refine h.trans ?_
    calc
      _ ≤ ginibreRingSpecialEnvelopeBase k^(ginibreRingSpecialDimension k l) *
          ((1+q)*(1+‖S‖))^p*Real.exp (4*(k:ℝ)*((1/3)*α)) := by
        gcongr
      _ = _ := by unfold s₀ ginibreRingSpecialEnvelopeScale; rw [mul_pow]; ring
  have hScale : 0 ≤ s₀ := by
    unfold s₀ ginibreRingSpecialEnvelopeScale ginibreRingSpecialEnvelopeBase
    positivity
  have hOrd (i : J) :
      ENNReal.ofReal (‖ginibreRingOrdinaryRedistributedFactor z X Y i‖^n) ≤ w i*g i*b i := by
    have h := norm_ginibreRingOrdinaryRedistributedFactor_pow_le hL n z X Y i
      (hX i) he hz hδ heq hc hc'
    have hPSD : (S i).PosSemidef := (hX i).add (Matrix.PosSemidef.one.smul
      (Complex.nonneg_iff.mpr ⟨hq,(Complex.ofReal_im q).symm⟩))
    have hr : 0 ≤ (S i).det.re^n := pow_nonneg (Complex.nonneg_iff.mp hPSD.det_nonneg).1 _
    have heShift : S i-((q+δ:ℝ):ℂ) • (1:M) = X i-(δ:ℂ) • (1:M) := by
      simp only [S,Complex.ofReal_add,add_smul]
      abel
    have hb : S i∈ginibreWishartRadialFailure (q+δ) ↔ ¬(X i-(δ:ℂ) • (1:M)).PosSemidef := by
      change ¬(S i-((q+δ:ℝ):ℂ) • (1:M)).PosSemidef ↔ _
      rw [heShift]
    refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
    dsimp only [w,g]
    rw [ENNReal.ofReal_mul (mul_nonneg hr (Real.exp_nonneg _)),ENNReal.ofReal_mul hr]
    congr 1
    rw [apply_ite (fun x : ℝ ↦ ENNReal.ofReal x)]
    simp only [b,ginibreFailureWeight,Set.piecewise,hb,ite_not,ENNReal.ofReal_one,a]
  have hProduct : (∏ i, g i) = ENNReal.ofReal
      (Real.exp (-c*(n:ℝ)*(∑ i, ginibreRingAngularGap Y i))) := by
    unfold g
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.exp_nonneg _),← Real.exp_sum,← Finset.mul_sum]
  calc
    _ = ENNReal.ofReal ‖f‖ * ∏ i, ENNReal.ofReal (‖ginibreRingOrdinaryRedistributedFactor z X Y i‖^n) := by
      unfold ginibreRingRedistributedIntegrand ginibreFormalFactoredDeterminant f ginibreRingOrdinaryRedistributedFactor
      simp only [norm_mul,norm_prod,norm_pow]
      rw [ENNReal.ofReal_mul (norm_nonneg _),ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ pow_nonneg (norm_nonneg _) _)]
    _ ≤ (ENNReal.ofReal s₀*ENNReal.ofReal ((1+‖S‖)^p)) * ∏ i, (w i*g i*b i) := by
      apply mul_le_mul'
      · rw [← ENNReal.ofReal_mul hScale]
        exact ENNReal.ofReal_le_ofReal hSpecial
      · exact Finset.prod_le_prod fun i _ ↦ hOrd i
    _ = _ := by simp only [Finset.prod_mul_distrib,hProduct,w,s₀,b]; ac_rfl

end NHBandPoisson
