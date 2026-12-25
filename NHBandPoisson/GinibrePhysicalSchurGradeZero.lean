module

public import NHBandPoisson.GinibrePhysicalFrameHeight
public import NHBandPoisson.GinibrePhysicalSchurGaussianBound

/-! The physical masses have the same sums as the flat masses, so the
quadratic Schur cost changes at second order in the prefix deviation.
This gives a two-sided bound for the actual grade-zero integral. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped BigOperators ENNReal Matrix.Norms.L2Operator ComplexOrder

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "X₀" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))
local notation "B" => FlagLowerEntry (k+1)

set_option maxHeartbeats 2500000 in
theorem abs_ginibreRingPhysicalSchurCost_sub_flat_le (x : X₀) (T : M)
    (hSmall : (k+1:ℝ)*ginibreFrameActualPrefixDeviation x≤1/128) :
    let η := 5*(24*(k+1:ℝ)*ginibreFrameActualPrefixDeviation x)^2
    |ginibreRingPhysicalSchurCost x T-(l+1:ℝ)*ginibreComplexFrobeniusSq T|≤
      η*(l+1:ℝ)*ginibreComplexFrobeniusSq T := by
  intro η
  let t := (k+1:ℝ)*ginibreFrameActualPrefixDeviation x
  let H := ginibreFramePhysicalPrefix x
  let F₀ := ginibreFrameSiteMass H
  let e := finRotate (l+1)
  let S := ginibreFrameSmoothedMass e H
  have ht : 0≤t := mul_nonneg (by positivity) (ginibreFrameActualPrefixDeviation_nonneg x)
  have ht' : t≤1/128 := hSmall
  have hH (i : J) : ‖H i-1‖≤8*t := by
    simpa only [t,Nat.cast_succ] using norm_ginibreFramePhysicalPrefix_sub_one_le
      (Nat.succ_pos k) x (by simpa only [t,Nat.cast_succ] using (ht'.trans (by norm_num : (1:ℝ)/128≤1/6))) i
  have hN (i : J) : ‖H i‖≤1+8*t := by
    have h := (norm_add_le (H i-1) (1:M)).trans (add_le_add (hH i) (show ‖(1:M)‖≤1 by rw [norm_one]))
    rw [sub_add_cancel,add_comm (8*t) 1] at h
    exact h
  have hF (i : J) : ‖F₀ i-1‖≤24*t := by
    change ‖H i*(H i)ᴴ-1‖≤_
    have he : H i*(H i)ᴴ-1=(H i-1)*(H i)ᴴ+((H i)ᴴ-1) := by noncomm_ring
    have hA : ‖(H i)ᴴ-1‖≤8*t := by
      rw [← Matrix.conjTranspose_one,← Matrix.conjTranspose_sub,Matrix.l2_opNorm_conjTranspose]
      exact hH i
    rw [he]
    calc
      _ ≤ ‖H i-1‖*‖(H i)ᴴ‖+‖(H i)ᴴ-1‖ := (norm_add_le _ _).trans
        (add_le_add (norm_mul_le _ _) le_rfl)
      _ ≤ 8*t*(1+8*t)+8*t := by
        rw [Matrix.l2_opNorm_conjTranspose]
        exact add_le_add (mul_le_mul (hH i) (hN i) (norm_nonneg _) (by positivity)) hA
      _ ≤ _ := by nlinarith only [ht,ht',mul_nonneg ht (sub_nonneg.mpr ht')]
  have hS (i : J) : ‖S i-1‖≤24*t := by
    let A := F₀ (e.symm i)-1
    let B₁ := F₀ i-1
    let C := F₀ (e i)-1
    have h : S i-1=(1/3:ℂ) • (A+B₁+C) := by
      change (1/3:ℂ) • (F₀ (e.symm i)+F₀ i+F₀ (e i))-1=(1/3:ℂ) • (A+B₁+C)
      have he : A+B₁+C=F₀ (e.symm i)+F₀ i+F₀ (e i)-(3:ℂ) • (1:M) := by
        unfold A B₁ C
        rw [show (3:ℂ) • (1:M)=(1:M)+1+1 by
          rw [← Nat.cast_ofNat (R:=ℂ),Nat.cast_smul_eq_nsmul]
          norm_num [three_nsmul]]
        abel
      rw [he,smul_sub,smul_smul]
      norm_num
    rw [h,norm_smul]
    have h₀ : ‖A+B₁+C‖≤24*t+24*t+24*t := (norm_add_le (A+B₁) C).trans
      (add_le_add ((norm_add_le A B₁).trans (add_le_add (hF _) (hF i))) (hF _))
    exact (mul_le_mul_of_nonneg_left h₀ (norm_nonneg _)).trans_eq (by
      rw [norm_div,norm_one,show ‖(3:ℂ)‖=3 by norm_num]
      ring)
  have hF₀ (i : J) : ‖F₀ i‖≤2 := by
    have h := (norm_add_le (F₀ i-1) (1:M)).trans (add_le_add (hF i) (show ‖(1:M)‖≤1 by rw [norm_one]))
    rw [sub_add_cancel] at h
    linarith only [h,ht']
  have hInv (i : J) : ‖(S i)⁻¹‖≤2 := by
    have h : ‖(1:M)-S i‖≤1/2 := by rw [norm_sub_rev]; linarith only [hS i,ht']
    have hv := norm_ginibreNeumannInverse_le (1-S i) (by norm_num) h
    rw [sub_sub_cancel] at hv
    exact hv.trans_eq (by norm_num)
  have hM := abs_ginibreSchurFrameCost_sub_flat_le F₀ S T
    (isUnit_det_ginibreFrameSmoothedMass _ (ginibreFramePhysicalPrefix_isUnit_det x))
    (by simpa only [Fintype.card_fin,Nat.cast_add,Nat.cast_one,Complex.ofReal_add,Complex.ofReal_natCast,
      Complex.ofReal_one] using sum_ginibreFramePhysicalSiteMass x)
    (by simpa only [Fintype.card_fin,Nat.cast_add,Nat.cast_one,Complex.ofReal_add,Complex.ofReal_natCast,
      Complex.ofReal_one] using sum_ginibreFramePhysicalSmoothedMass x)
    (show 0≤24*t by positivity) (show (0:ℝ)≤2 by norm_num) hF hS hF₀ hInv
  simp only [Fintype.card_fin,Nat.cast_add,Nat.cast_one] at hM
  unfold ginibreRingPhysicalSchurCost
  refine hM.trans_eq ?_
  unfold η t
  ring

def ginibreRingPhysicalGradeZeroIntegral (a : ℂ) (x : X₀) (z : F → ℂ) (W : ℝ) : ℝ≥0∞ :=
  let T (t : B → ℂ) := schurFlagUpperOfSpectral (fun i ↦ z i-a) t
  let N := (l+1:ℝ)*W
  (ENNReal.ofReal (N/Real.pi))^(Fintype.card B)*
    ∫⁻ t : B → ℂ, ENNReal.ofReal
      (Real.exp (-(W*ginibreRingPhysicalSchurCost x (T t)+W*ginibreRingPhysicalSchurMixedError a x (T t))))

set_option maxHeartbeats 3100000 in
theorem exists_ginibreRingPhysicalGradeZero_sandwich (k : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ {l : ℕ}
      (x : GinibreHermitianComponent (k+1) → RingIncrements (l+1))
      (a : ℂ) (z : Fin (k+1) → ℂ) {W : ℝ}, 0<W → ‖a‖≤1 →
      (∀ i, ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i)≤1/160) →
      (k+1:ℝ)*ginibreFrameActualPrefixDeviation x≤1/128 →
      let u := C*Real.sqrt (W*ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x))
      u<2 →
      let η := 5*(24*(k+1:ℝ)*ginibreFrameActualPrefixDeviation x)^2
      let cLower := (1-u/2)*(1-η)
      let cUpper := (1+u/2)*(1+η)
      let z₀ := ((l+1:ℝ)*W)*∑ j, ‖z j-a‖^2
      let Z := ginibreRingPhysicalGradeZeroIntegral a x z W
      ENNReal.ofReal (Real.exp (-cUpper*z₀-u/2))*(ENNReal.ofReal (cUpper⁻¹))^(Fintype.card (FlagLowerEntry (k+1)))≤Z ∧
      Z≤ENNReal.ofReal (Real.exp (-cLower*z₀+u/2))*(ENNReal.ofReal (cLower⁻¹))^(Fintype.card (FlagLowerEntry (k+1))) := by
  obtain ⟨C,hC,Hmix⟩ := exists_abs_ginibreRingPhysicalSchurMixedError_le k
  refine ⟨C,hC,?_⟩
  intro l x a z W hW ha hx hSmall u hu η cLower cUpper z₀ Z
  let T (t : FlagLowerEntry (k+1) → ℂ) := schurFlagUpperOfSpectral (fun j ↦ z j-a) t
  let N := (l+1:ℝ)*W
  let Q := ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x)
  have hQ : 0≤Q := ginibreFrameFieldQuartic_nonneg _
  have hN : 0<N := by unfold N; positivity
  have hu₀ : 0≤u := mul_nonneg hC.le (Real.sqrt_nonneg _)
  have hη : 0≤η := by unfold η; positivity
  have hη' : η<1 := by
    have hD := ginibreFrameActualPrefixDeviation_nonneg x
    have hh : 0≤(k+1:ℝ)*ginibreFrameActualPrefixDeviation x := by positivity
    unfold η
    rw [mul_assoc]
    have hc := pow_le_pow_left₀ (by positivity : 0≤24*((k+1:ℝ)*ginibreFrameActualPrefixDeviation x))
      (mul_le_mul_of_nonneg_left hSmall (by norm_num : (0:ℝ)≤24)) 2
    linarith only [hc]
  have hX (t : FlagLowerEntry (k+1) → ℂ) :
      |W*ginibreRingPhysicalSchurCost x (T t)-N*((T t)ᴴ*T t).trace.re|≤
        η*N*((T t)ᴴ*T t).trace.re := by
    rw [show N*((T t)ᴴ*T t).trace.re=W*((l+1:ℝ)*((T t)ᴴ*T t).trace.re) by unfold N; ring,
      ← mul_sub,abs_mul,abs_of_pos hW]
    rw [← ginibreComplexFrobeniusSq_eq_trace_re]
    exact (mul_le_mul_of_nonneg_left (abs_ginibreRingPhysicalSchurCost_sub_flat_le x (T t) hSmall) hW.le).trans_eq
      (by unfold N; ring)
  have hE (t : FlagLowerEntry (k+1) → ℂ) :
      |W*ginibreRingPhysicalSchurMixedError a x (T t)|≤u*Real.sqrt (W*ginibreRingPhysicalSchurCost x (T t)) := by
    rw [abs_mul,abs_of_pos hW]
    calc
      _ ≤ W*(C*Real.sqrt (ginibreRingPhysicalSchurCost x (T t))*Real.sqrt Q) :=
        mul_le_mul_of_nonneg_left (Hmix x a (T t) ha hx) hW.le
      _ = _ := by
        unfold u
        rw [Real.sqrt_mul hW.le,Real.sqrt_mul hW.le]
        nth_rw 1 [← Real.sq_sqrt hW.le]
        ring
  exact lintegral_ginibreSchurUpper_gradeZero_sandwich (fun j ↦ z j-a)
    (fun t ↦ W*ginibreRingPhysicalSchurCost x (T t))
    (fun t ↦ W*ginibreRingPhysicalSchurMixedError a x (T t)) hN hη hη' hu₀ hu hX hE

end NHBandPoisson
