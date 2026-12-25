module

public import NHBandPoisson.CrossoverFilteredCoordinateSumMoments
public import NHBandPoisson.CrossoverFilteredWickContraction
public import NHBandPoisson.CrossoverScalarPairLagLimits
public import NHBandPoisson.SquareMomentComparison

/-! Every fixed pair of coordinates in a filtered Gaussian grid has
the scalar covariance limit, with a square error uniform in cyclic lag. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Topology Fin.IntCast Fin.CommRing

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I] {l : ℕ}
local notation "J" => Fin (l+1)
local notation "e" => Equiv.symm (finRotate (l+1))
local notation "ν" => Measure.pi (fun _ : J×I ↦ gaussianReal 0 1)

set_option maxHeartbeats 5000000 in
theorem crossoverFilteredCoordinateMonomialMean_pair_lag
    (w : ℕ→ℝ) (d : ℕ) (u v : I) (i : J) :
    crossoverFilteredCoordinateMonomialMean e (Finset.range (l+1)) w ![d,0] ![u,v] i=
      if u=v then crossoverScalarFilterLagCovariance (l+1) w d else 0 := by
  rw [crossoverFilteredCoordinateMonomialMean_pair_eq_contraction]
  unfold crossoverInnovationContraction
  by_cases huv : u=v
  · subst v
    simp only [ite_true,crossoverScalarFilterLagCovariance]
    apply Finset.sum_congr rfl
    intro a _
    let b := (a+d)%(l+1)
    have hb : b∈Finset.range (l+1) := Finset.mem_range.mpr (Nat.mod_lt _ (Nat.succ_pos _))
    have hEq (t : ℕ) (ht : t∈Finset.range (l+1)) : ((e^(a+d)) i,u)=((e^(t+0)) i,u) ↔ t=b := by
      simp only [Prod.mk.injEq,and_true,add_zero,finRotate_symm_pow_apply_sub_cast]
      have hFin : Fin.ofNat (l+1) (a+d)=Fin.ofNat (l+1) b :=
        Fin.ext (by simp only [Fin.val_ofNat,b,Nat.mod_mod])
      rw [hFin]
      constructor
      · intro H
        have H' : Fin.ofNat (l+1) b=Fin.ofNat (l+1) t := by
          apply (Equiv.neg J).injective
          exact add_left_cancel (by simpa only [sub_eq_add_neg,Equiv.neg_apply] using H)
        have hh := congrArg Fin.val H'
        simp only [Fin.val_ofNat,Nat.mod_eq_of_lt (Finset.mem_range.mp hb),
          Nat.mod_eq_of_lt (Finset.mem_range.mp ht)] at hh
        exact hh.symm
      · rintro rfl
        rfl
    rw [Finset.sum_eq_single_of_mem b hb]
    · simp only [(hEq b hb).2 rfl,ite_true,b]
    · intro t ht hne
      exact ite_eq_right (fun H ↦ hne ((hEq t ht).mp H))
  · rw [ite_eq_right huv]
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro b _
    exact ite_eq_right (fun H ↦ huv (congrArg Prod.snd H))

def crossoverBulkGaussianCoordinateLag (w : ℕ→ℝ) (W : ℝ) (d : J) (u v : I)
    (x : J×I→ℝ) : ℝ :=
  let X := crossoverFilteredCoordinate e (Finset.range (l+1)) w x
  (∑ i : J,X i u*X (i+d) v)/W

def crossoverBulkGaussianCoordinateLagMean (w : ℕ→ℝ) (W : ℝ) (d : J) (u v : I) : ℝ :=
  if u=v then ((l+1:ℕ):ℝ)/W*crossoverScalarFilterLagCovariance (l+1) w d.val else 0

set_option maxHeartbeats 5100000 in
theorem memLp_and_integral_sq_crossoverBulkGaussianCoordinateLag_sub (w : ℕ→ℝ) (W : ℝ)
    (d : J) (u v : I) :
    let X (x : J×I→ℝ) := crossoverBulkGaussianCoordinateLag w W d u v x-
      crossoverBulkGaussianCoordinateLagMean w W d u v
    MemLp X 2 ν ∧ (∫ x,X x^2 ∂ν)≤
      (((l+1:ℕ):ℝ)/W^2)*crossoverCyclicMonomialVarianceBound 2*
        (∑ j ∈ Finset.range (l+1),|w j|)^4 := by
  intro X
  let T := Finset.range (l+1)
  let A : Fin 2→ℕ := ![d.val,0]
  let p : Fin 2→I := ![u,v]
  let c := if u=v then crossoverScalarFilterLagCovariance (l+1) w d.val else 0
  let Y (x : J×I→ℝ) := ∑ i : J,crossoverCenteredFilteredCoordinateMonomial e T w A p i x
  have hEq (x : J×I→ℝ) : X x=Y x/W := by
    let Z := crossoverFilteredCoordinate e T w x
    have hMean : crossoverBulkGaussianCoordinateLagMean w W d u v=(((l+1:ℕ):ℝ)*c)/W := by
      by_cases huv : u=v <;> simp [c,crossoverBulkGaussianCoordinateLagMean,huv]
      ring
    have hY (i : J) : crossoverCenteredFilteredCoordinateMonomial e T w A p (i+d) x=
        Z i u*Z (i+d) v-c := by
      rw [crossoverCenteredFilteredCoordinateMonomial_eq_product_sub_mean,Fin.prod_univ_two]
      simp only [A,p,Matrix.cons_val_zero,Matrix.cons_val_one,pow_zero,Equiv.Perm.one_apply]
      rw [show (e^d.val) (i+d)=i from by
        rw [finRotate_symm_pow_apply_sub_cast,show Fin.ofNat (l+1) d.val=d from
          Fin.ext (Nat.mod_eq_of_lt d.isLt),add_sub_cancel_right]]
      rw [show _ = c from crossoverFilteredCoordinateMonomialMean_pair_lag w d.val u v (i+d)]
    have hSum : Y x=∑ i : J,(Z i u*Z (i+d) v-c) := by
      unfold Y
      rw [← Equiv.sum_comp (Equiv.addRight d)]
      exact Finset.sum_congr rfl fun i _ ↦ hY i
    change (∑ i : J,Z i u*Z (i+d) v)/W-crossoverBulkGaussianCoordinateLagMean w W d u v=_
    rw [hMean,hSum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,sub_div]
  have hMeas : Measurable X := by
    unfold X crossoverBulkGaussianCoordinateLag
    apply Measurable.sub_const
    apply Measurable.div_const
    apply Finset.measurable_fun_sum
    intro i _
    unfold crossoverFilteredCoordinate crossoverFilteredInnovation
    fun_prop
  have hI : Integrable (fun x ↦ Y x^2) ν := integrable_sq_sum_crossoverCenteredFilteredCoordinateMonomial e T w A p
  refine ⟨(memLp_two_iff_integrable_sq hMeas.aestronglyMeasurable).mpr ?_,?_⟩
  · simp_rw [hEq,div_pow]
    exact hI.div_const _
  · simp_rw [hEq,div_pow,integral_div]
    have h := integral_sq_sum_crossoverCenteredFilteredCoordinateMonomial_le e T w A p
    simp only [Fintype.card_fin,show 2*(2:ℕ)=4 from rfl] at h
    exact (div_le_div_of_nonneg_right h (sq_nonneg W)).trans_eq (by unfold T; ring)

set_option maxHeartbeats 5600000 in
theorem tendsto_integral_abs_crossoverBulkGaussianCoordinateLag_sub
    {δ q₀ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hq₀ : 0≤q₀) (hq₀' : q₀≤1-δ)
    (q W : ℕ→ℝ) (hq : Tendsto q atTop (𝓝 q₀)) (hW : Tendsto W atTop atTop)
    (hBulk : ∀ᶠ n in atTop,0≤q n ∧ q n≤1-δ)
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop)
    (hτ : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/W n) atTop (𝓝 τ))
    (d : ℤ) (u v : I) :
    let Sites (n : ℕ) := Fin (l n+1)
    let μ (n : ℕ) := Measure.pi (fun _ : Sites n×I ↦ gaussianReal 0 1)
    let w (n : ℕ) := crossoverPinnedScalarFilter (l n+1) (crossoverScalarARWeight (q n) (l n+1))
    let a := if u=v then τ*((crossoverScalarARParameter q₀)^d.natAbs*crossoverScalarInfiniteVariance q₀) else 0
    Tendsto (fun n ↦ ∫ x,|crossoverBulkGaussianCoordinateLag (w n) (W n) (Int.cast d : Sites n) u v x-a| ∂μ n)
      atTop (𝓝 0) := by
  intro Sites μ w a
  let U (n : ℕ) := crossoverBulkGaussianCoordinateLag (w n) (W n) (Int.cast d : Sites n) u v
  let b (n : ℕ) := crossoverBulkGaussianCoordinateLagMean (w n) (W n) (Int.cast d : Sites n) u v
  let C := crossoverCyclicMonomialVarianceBound 2*(24/δ^2)^4
  let D (n : ℕ) := (((l n+1:ℕ):ℝ)/W n^2)*C
  let : ∀ n,IsProbabilityMeasure (μ n) := fun n ↦ inferInstanceAs (IsProbabilityMeasure (Measure.pi
    fun _ : Sites n×I ↦ gaussianReal 0 1))
  have hCov (n : ℕ) : crossoverScalarFilterLagCovariance (l n+1) (w n) (Int.cast d : Sites n).val=
      crossoverScalarFilterLagCovariance (l n+1) (w n) d.natAbs :=
    crossoverScalarFilterLagCovariance_intCast (L:=l n+1) (w n) d
  have hMean : Tendsto b atTop (𝓝 a) := by
    by_cases h : u=v
    · simp only [b,a,crossoverBulkGaussianCoordinateLagMean,ite_eq_left h,hCov]
      exact hτ.mul (tendsto_crossoverScalarAR_pinned_lag_covariance hδ hδ₁ hq₀ hq₀' q hq hBulk l hl d.natAbs)
    · simpa only [b,a,crossoverBulkGaussianCoordinateLagMean,ite_eq_right h] using tendsto_const_nhds (x:=0)
  have hScale : Tendsto D atTop (𝓝 0) := by
    have h := (hτ.mul (tendsto_inv_atTop_zero.comp hW)).mul_const C
    simp only [mul_zero,zero_mul] at h
    refine h.congr fun n ↦ ?_
    change (((l n+1:ℕ):ℝ)/W n*(W n)⁻¹)*C=_
    simp only [D,div_eq_mul_inv]
    rw [← inv_pow,pow_two]
    ring
  have hV : ∀ᶠ n in atTop,MemLp (fun x ↦ U n x-b n) 2 (μ n) ∧
      (∫ x,(U n x-b n)^2 ∂μ n)≤D n := by
    filter_upwards [hBulk] with n hn
    obtain ⟨hL,hM⟩ := memLp_and_integral_sq_crossoverBulkGaussianCoordinateLag_sub
      (w n) (W n) (Int.cast d : Sites n) u v
    have hBound : (∑ j ∈ Finset.range (l n+1),|w n j|)≤24/δ^2 := by
      refine (sum_abs_crossoverPinnedScalarFilter_le (Nat.succ_pos _) _).trans ?_
      have hu := sum_abs_crossoverScalarARWeight_tail_le hn.1 hδ hδ₁ hn.2
        (Nat.succ_pos (l n)) (Nat.zero_le (l n+1))
      simp only [Nat.Ico_zero_eq_range,pow_zero,mul_one] at hu
      change 2*(∑ j ∈ Finset.range (l n+1),|crossoverScalarARWeight (q n) (l n+1) j|)≤_
      change (∑ j ∈ Finset.range (l n+1),|crossoverScalarARWeight (q n) (l n+1) j|)≤_ at hu
      exact (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)
    refine ⟨hL,hM.trans ?_⟩
    unfold D C
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hBound 4)
      (mul_nonneg (by positivity) (crossoverCyclicMonomialVarianceBound_nonneg _))
  have hUpper := (Real.continuous_sqrt.continuousAt.tendsto.comp hScale).add ((hMean.sub_const a).abs)
  simp only [Real.sqrt_zero,sub_self,abs_zero,add_zero] at hUpper
  refine squeeze_zero' (Eventually.of_forall fun n ↦ integral_nonneg fun _ ↦ abs_nonneg _) ?_ hUpper
  filter_upwards [hV] with n hVn
  obtain ⟨hL,hM⟩ := hVn
  have hJ : Integrable (fun x ↦ |U n x-b n|) (μ n) := (hL.integrable (by norm_num)).norm
  have hJ' : Integrable (fun x ↦ |U n x-b n|+|b n-a|) (μ n) := hJ.add (integrable_const _)
  have hI : Integrable (fun x ↦ U n x-a) (μ n) :=
    ((hL.integrable (by norm_num)).add (integrable_const (b n-a))).congr
      (ae_of_all _ fun x ↦ by change U n x-b n+(b n-a)=U n x-a; ring)
  calc
    _ ≤ ∫ x,|U n x-b n|+|b n-a| ∂μ n := by
      apply integral_mono (by simpa only [Real.norm_eq_abs] using hI.norm) hJ'
      intro x
      change |U n x-a|≤|U n x-b n|+|b n-a|
      rw [show U n x-a=(U n x-b n)+(b n-a) by ring]
      exact abs_add_le _ _
    _ = (∫ x,|U n x-b n| ∂μ n)+|b n-a| := by
      rw [integral_add hJ (integrable_const _),integral_const,probReal_univ,one_smul]
    _ ≤ _ :=
      add_le_add ((integral_abs_le_sqrt_integral_sq hL).trans (Real.sqrt_le_sqrt hM)) le_rfl

theorem integrable_and_integral_abs_crossoverBulkGaussianCoordinateLag_le
    (w : ℕ→ℝ) (W : ℝ) (d : J) (u v : I) :
    let A := ∑ j ∈ Finset.range (l+1),|w j|
    let U := crossoverBulkGaussianCoordinateLag w W d u v
    let b := crossoverBulkGaussianCoordinateLagMean w W d u v
    Integrable U ν ∧ (∫ x,|U x| ∂ν)≤
      Real.sqrt ((((l+1:ℕ):ℝ)/W^2)*crossoverCyclicMonomialVarianceBound 2*A^4)+|b| := by
  intro A U b
  obtain ⟨hL,hM⟩ := memLp_and_integral_sq_crossoverBulkGaussianCoordinateLag_sub w W d u v
  have hI : Integrable U ν := ((hL.integrable (by norm_num)).add (integrable_const b)).congr
    (.of_forall fun x ↦ by change U x-b+b=U x; exact sub_add_cancel _ _)
  refine ⟨hI,?_⟩
  have hJ : Integrable (fun x ↦ |U x-b|) ν := (hL.integrable (by norm_num)).norm
  calc
    _ ≤ ∫ x,|U x-b|+|b| ∂ν := by
      apply integral_mono hI.norm (hJ.add (integrable_const _))
      intro x
      change |U x|≤|U x-b|+|b|
      simpa only [sub_add_cancel] using abs_add_le (U x-b) b
    _ = (∫ x,|U x-b| ∂ν)+|b| := by
      rw [integral_add hJ (integrable_const _),integral_const,probReal_univ,one_smul]
    _ ≤ _ := add_le_add ((integral_abs_le_sqrt_integral_sq hL).trans (Real.sqrt_le_sqrt hM)) le_rfl

theorem integral_abs_crossoverBulkGaussianCoordinateLag_le_of_bounds
    (w : ℕ→ℝ) {W A E : ℝ} (hW : 1≤W) (hA : (∑ j ∈ Finset.range (l+1),|w j|)≤A)
    (hE : ((l+1:ℕ):ℝ)/W≤E) (d : J) (u v : I) :
    (∫ x,|crossoverBulkGaussianCoordinateLag w W d u v x| ∂ν)≤
      Real.sqrt (E*crossoverCyclicMonomialVarianceBound 2*A^4)+E*A^2 := by
  have hW₀ : 0<W := zero_lt_one.trans_le hW
  have hA₀ : 0≤A := (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans hA
  have hE₀ : 0≤E := (div_nonneg (by positivity) hW₀.le).trans hE
  have hC := crossoverCyclicMonomialVarianceBound_nonneg 2
  have hScale : ((l+1:ℕ):ℝ)/W^2≤E := by
    rw [pow_two,← div_div]
    exact (div_le_self (by positivity) hW).trans hE
  apply (integrable_and_integral_abs_crossoverBulkGaussianCoordinateLag_le w W d u v).2.trans
  apply add_le_add
  · apply Real.sqrt_le_sqrt
    exact mul_le_mul (mul_le_mul_of_nonneg_right hScale hC)
      (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hA 4) (by positivity) (by positivity)
  · unfold crossoverBulkGaussianCoordinateLagMean
    by_cases h : u=v
    · rw [if_pos h,abs_mul,abs_of_nonneg (by positivity : 0≤((l+1:ℕ):ℝ)/W)]
      exact mul_le_mul hE ((abs_crossoverScalarFilterLagCovariance_le w d.val).trans
        (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hA 2)) (abs_nonneg _) hE₀
    · rw [if_neg h,abs_zero]
      positivity

end NHBandPoisson
