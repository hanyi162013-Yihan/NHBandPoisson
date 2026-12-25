module

public import NHBandPoisson.GibbsConcentration

/-! Restrict to the small-increment cube. Contracting the profile by
a factor of two gives an exponential bound for its squared increment norm. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace NHBandPoisson

theorem periodicEnergy_half_gap_of_curvature {ℓ : ℕ} {δ η q : ℝ}
    (hCurv : ∀ x v : Fin ℓ → ℝ, (∀ i,|x i|≤η) →
      δ/9*(∑ i,v i^2)≤periodicEnergyCurvature q x v)
    (y : Fin ℓ → ℝ) (hy : ∀ i,|y i|≤η) :
    δ/24*(∑ i,y i^2)≤periodicEnergy q y-periodicEnergy q (fun i ↦ (1/2:ℝ)*y i) := by
  let f (t : ℝ) := periodicEnergy q (fun i ↦ (0:ℝ)+t*y i)
  let K := δ/9*(∑ i,y i^2)
  let p (t : ℝ) := deriv f t-K*t
  let g (t : ℝ) := f t-K/2*t^2
  have hf (t : ℝ) : HasDerivAt f (∑ i,y i*periodicScore q (fun j ↦ (0:ℝ)+t*y j) i) t :=
    periodicEnergy_firstDerivative q (0 : Fin ℓ → ℝ) y t
  have hg (t : ℝ) : HasDerivAt g (p t) t := by
    have hd := (hf t).differentiableAt.hasDerivAt.sub (((hasDerivAt_id t).pow 2).const_mul (K/2))
    convert hd using 1
    · funext x
      rfl
    · simp only [p,id_eq]
      ring
  have hp (t : ℝ) : HasDerivAt p
      (periodicEnergyCurvature q (fun i ↦ 0+t*y i) y-K) t := by
    have h := (hasDerivAt_deriv_periodicEnergy q (0 : Fin ℓ → ℝ) y t).sub ((hasDerivAt_id t).const_mul K)
    convert h using 1
    · funext x
      rfl
    · simp only [mul_one,Pi.zero_apply]
  have hP : MonotoneOn p (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact (continuous_iff_continuousAt.mpr fun t ↦ (hp t).continuousAt).continuousOn
    · exact fun t _ ↦ (hp t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hp t).deriv]
      apply sub_nonneg.mpr
      have ht' : t∈Icc (0:ℝ) 1 := interior_subset ht
      apply hCurv
      intro i
      rw [zero_add,abs_mul,abs_of_nonneg ht'.1]
      exact (mul_le_mul_of_nonneg_right ht'.2 (abs_nonneg _)).trans_eq (one_mul _) |>.trans (hy i)
  have hP₀ : p 0=0 := by
    unfold p
    rw [(hf 0).deriv]
    simp [periodicScore,localScore]
  have hG : MonotoneOn g (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact (continuous_iff_continuousAt.mpr fun t ↦ (hg t).continuousAt).continuousOn
    · exact fun t _ ↦ (hg t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hg t).deriv,← hP₀]
      exact hP (by norm_num) (interior_subset ht) (interior_subset ht).1
  have hHalf := hG (show (1/2:ℝ)∈Icc 0 1 by norm_num) (show (1:ℝ)∈Icc 0 1 by norm_num) (by norm_num)
  simp only [g,f,zero_add,one_mul,one_pow] at hHalf
  dsimp [K] at hHalf
  linarith

private theorem mul_le_quadratic_add {a b s : ℝ} (hs : 0<s) :
    b*a≤s*a^2+b^2/(4*s) := by
  apply (mul_le_mul_iff_of_pos_right (show 0<4*s by positivity)).mp
  calc
    b*a*(4*s)≤b*a*(4*s)+(2*s*a-b)^2 := le_add_of_nonneg_right (sq_nonneg _)
    _=(s*a^2+b^2/(4*s))*(4*s) := by
      field_simp
      ring

noncomputable def gibbsIncrementEnergyThreshold (ℓ : ℕ) (δ W L u : ℝ) : ℝ :=
  ((ℓ:ℝ)*Real.log 2+3*L^2*(ℓ:ℝ)/(δ*W)+u)/(δ*W/48)

theorem gibbsIncrementEnergyTail_le {δ η q W L u : ℝ} {k : ℕ}
    (hδ : 0<δ) (hW : 0<W) (hL : 0≤L)
    (hCurv : ∀ x v : Fin (k+1) → ℝ, (∀ i,|x i|≤η) →
      δ/9*(∑ i,v i^2)≤periodicEnergyCurvature q x v)
    {H : RingIncrements (k+1) → ℝ} (hH : Measurable H)
    (hLip : ∀ y z,H y-H z≤L*∑ i,|y.val i-z.val i|) :
    (∫⁻ y in {y : RingIncrements (k+1) | (∀ i,|y.val i|≤η) ∧
      gibbsIncrementEnergyThreshold (k+1) δ W L u<∑ i,y.val i^2},
      gibbsWeight q W H y ∂pinnedIncrementMeasure k)≤
      ENNReal.ofReal (Real.exp (-u))*∫⁻ y,gibbsWeight q W H y ∂pinnedIncrementMeasure k := by
  let ℓ : ℕ := k+1
  let ν := pinnedIncrementMeasure k
  let s := δ*W/48
  let M := 3*L^2*(ℓ:ℝ)/(δ*W)
  let G := gibbsWeight (ℓ := ℓ) q W H
  have hs : 0<s := by dsimp [s]; positivity
  let t := Real.exp (-(ℓ:ℝ)*Real.log 2-u)
  let U : Set (RingIncrements ℓ) := {y | (∀ i,|y.val i|≤η) ∧
    gibbsIncrementEnergyThreshold ℓ δ W L u<∑ i,y.val i^2}
  have hG : Measurable G := measurable_gibbsWeight q W hH
  have hMap : Measurable (fun y : RingIncrements ℓ ↦ (1/2:ℝ)•y) := measurable_const_smul _
  have hGH : Measurable (fun y : RingIncrements ℓ ↦ G ((1/2:ℝ)•y)) := hG.comp hMap
  have hU : MeasurableSet U := (measurableSet_incrementCube ℓ η).inter
    (measurableSet_lt measurable_const (Finset.measurable_fun_sum _ fun i _ ↦
      (((continuous_apply i).comp continuous_subtype_val).pow 2).measurable))
  have hLipYoung (y : RingIncrements ℓ) :
      H y-H ((1/2:ℝ)•y)≤s*(∑ i,y.val i^2)+M := by
    let Q := ∑ i,y.val i^2
    have hQ : 0≤Q := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have he (i : Fin ℓ) : |y.val i-(((1/2:ℝ)•y : RingIncrements ℓ).val i)|=(1/2:ℝ)*|y.val i| := by
      change |y.val i-(1/2:ℝ)*y.val i|=_
      rw [show y.val i-(1/2:ℝ)*y.val i=(1/2:ℝ)*y.val i by ring,abs_mul,abs_of_nonneg (by norm_num : 0≤(1/2:ℝ))]
    have hY := mul_le_quadratic_add (a := Real.sqrt Q) (b := L/2*Real.sqrt (ℓ:ℝ)) hs
    rw [Real.sq_sqrt hQ] at hY
    refine (hLip y ((1/2:ℝ)•y)).trans ?_
    simp_rw [he,← Finset.mul_sum]
    calc
      _ = L/2*(∑ i,|y.val i|) := by ring
      _ ≤ L/2*Real.sqrt ((ℓ:ℝ)*Q) :=
        mul_le_mul_of_nonneg_left (sum_abs_direction_le y) (div_nonneg hL (by norm_num))
      _ = (L/2*Real.sqrt (ℓ:ℝ))*Real.sqrt Q := by
        rw [Real.sqrt_mul (Nat.cast_nonneg ℓ),mul_assoc]
      _ ≤ s*Q+(L/2*Real.sqrt (ℓ:ℝ))^2/(4*s) := hY
      _ = _ := by
        rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg ℓ)]
        dsimp [s,M]
        field_simp
        ring
  have hPoint (y : RingIncrements ℓ) (hy : y∈U) :
      G y≤ENNReal.ofReal t*G ((1/2:ℝ)•y) := by
    have hV := periodicEnergy_half_gap_of_curvature hCurv y.val hy.1
    have hL' := hLipYoung y
    have hScale := (div_lt_iff₀ hs).mp (show ((ℓ:ℝ)*Real.log 2+M+u)/s<(∑ i,y.val i^2) from hy.2)
    have hMul := mul_le_mul_of_nonneg_right hV hW.le
    unfold G gibbsWeight t
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    change -W*periodicEnergy q y.val+H y≤
      -(ℓ:ℝ)*Real.log 2-u+(-W*periodicEnergy q (fun i ↦ (1/2:ℝ)*y.val i)+H ((1/2:ℝ)•y))
    change ((ℓ:ℝ)*Real.log 2+M+u)<(∑ i,y.val i^2)*s at hScale
    dsimp only [s] at hL' hScale
    linarith only [hL', hScale, hMul]
  have hDim : Module.finrank ℝ (RingIncrements (k+1))=k := by
    rw [← (pinnedIncrementEquiv k).toLinearEquiv.finrank_eq,Module.finrank_pi]
    simp
  have hMapInt : (∫⁻ y,G ((1/2:ℝ)•y) ∂ν)=ENNReal.ofReal ((2:ℝ)^k)*∫⁻ y,G y ∂ν := by
    rw [← lintegral_map hG hMap,Measure.map_addHaar_smul ν (by norm_num : (1/2:ℝ)≠0),
      lintegral_smul_measure,smul_eq_mul,hDim,← inv_pow]
    norm_num
    rfl
  have hExp : Real.exp ((k:ℝ)*Real.log 2)=(2:ℝ)^k := by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
  have hFactor : ENNReal.ofReal t*ENNReal.ofReal ((2:ℝ)^k)≤ENNReal.ofReal (Real.exp (-u)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← hExp,← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hlog : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
    have hℓ' : (ℓ:ℝ)=(k:ℝ)+1 := by simp [ℓ]
    rw [hℓ']
    ring_nf
    linarith
  change (∫⁻ y in U,G y ∂ν)≤_
  calc
    _ ≤ ∫⁻ y in U,ENNReal.ofReal t*G ((1/2:ℝ)•y) ∂ν := setLIntegral_mono' hU hPoint
    _ ≤ ∫⁻ y,ENNReal.ofReal t*G ((1/2:ℝ)•y) ∂ν := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal t*ENNReal.ofReal ((2:ℝ)^k)*(∫⁻ y,G y ∂ν) := by
      rw [lintegral_const_mul _ hGH,hMapInt,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right hFactor zero_le

end NHBandPoisson
