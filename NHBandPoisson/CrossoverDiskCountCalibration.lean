module

public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Combinatorics.Enumerative.Stirling

/-! Disk count inequalities that calibrate the multipliers in a crossover
factorial density comparison. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace NHBandPoisson

/-- The logarithmic Palm count supplies the upper bound on the pair
multiplier and the unconditioned disk variance supplies the lower bound. -/
theorem crossover_pairMultiplier_eq_one
    (A B E : ℝ → ℝ) (θ : ℝ)
    (hA : Tendsto (fun s ↦ A s / s) atTop (𝓝 1))
    (hB : Tendsto (fun s ↦ B s / s^2) atTop (𝓝 1))
    (hE : Tendsto (fun s ↦ E s / s) atTop (𝓝 0))
    (hPalm : ∀ᶠ s in atTop, θ*A s≤s+E s)
    (hVar : ∀ᶠ s in atTop, 0≤θ*B s+s-s^2) : θ=1 := by
  have hPos : ∀ᶠ s : ℝ in atTop, 0<s := eventually_gt_atTop 0
  have hUpper : θ≤1 := by
    have hLim : Tendsto (fun s : ℝ ↦ 1+E s/s) atTop (𝓝 1) := by
      simpa only [add_zero] using tendsto_const_nhds.add hE
    have hIneq : ∀ᶠ s : ℝ in atTop, θ*(A s/s)≤1+E s/s := by
      filter_upwards [hPos,hPalm] with s hs h
      simpa only [add_div,div_self hs.ne',mul_div_assoc] using
        div_le_div_of_nonneg_right h hs.le
    simpa only [mul_one] using le_of_tendsto_of_tendsto (hA.const_mul θ) hLim hIneq
  have hLower : 1≤θ := by
    have hLim : Tendsto (fun s : ℝ ↦ θ*(B s/s^2)+s⁻¹) atTop (𝓝 θ) := by
      simpa only [mul_one,add_zero] using (hB.const_mul θ).add tendsto_inv_atTop_zero
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hLim
    filter_upwards [hPos,hVar] with s hs h
    have h' : s^2≤θ*B s+s := by linarith
    have hDiv := div_le_div_of_nonneg_right h' (sq_nonneg s)
    have hsDiv : s/s^2=s⁻¹ := by field_simp
    simpa only [add_div,mul_div_assoc,div_self (pow_ne_zero _ hs.ne'),hsDiv] using hDiv
  exact le_antisymm hUpper hLower

private theorem abs_pow_sub_one_le_diskCountBound (m : ℕ) {ε y : ℝ}
    (hε : 0<ε) (hy : 0≤y) :
    |y^m-1|≤(m:ℝ)*(ε*(1+y^(2*(m-1)))+(y-1)^2/(4*ε)) := by
  let P := (max y 1)^(m-1)
  have hGeom := abs_pow_sub_pow_le (a:=y) (b:=(1:ℝ)) (n:=m)
  simp only [one_pow,abs_of_nonneg hy,abs_one] at hGeom
  have hFour : 0<4*ε := by positivity
  have hYoung : |y-1| * P≤ε*P^2+(y-1)^2/(4*ε) := by
    apply (mul_le_mul_iff_of_pos_right hFour).mp
    rw [add_mul,div_mul_cancel₀ _ hFour.ne',← sq_abs (y-1)]
    nlinarith only [sq_nonneg (|y-1|-2*ε*P)]
  have hP : P^2≤1+y^(2*(m-1)) := by
    unfold P
    rw [← pow_mul,Nat.mul_comm (m-1) 2]
    rcases le_total y 1 with h | h
    · rw [max_eq_right h,one_pow]
      exact le_add_of_nonneg_right (pow_nonneg hy _)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_left zero_le_one
  refine hGeom.trans ?_
  change |y-1| * (m:ℝ)*P≤_
  calc
    _ = (m:ℝ)*(|y-1| * P) := by ring
    _ ≤ (m:ℝ)*(ε*P^2+(y-1)^2/(4*ε)) := mul_le_mul_of_nonneg_left hYoung (Nat.cast_nonneg _)
    _ ≤ _ := by gcongr

/-- A second-moment deviation and a bounded higher moment control the
normalized disk count moment at any fixed rank. -/
theorem crossover_abs_integral_countPow_sub_one_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (m : ℕ) {ε : ℝ} (hε : 0<ε)
    (hPos : 0≤ᵐ[μ] f) (hM : Integrable (fun x ↦ f x^m) μ)
    (hH : Integrable (fun x ↦ f x^(2*(m-1))) μ)
    (hV : Integrable (fun x ↦ (f x-1)^2) μ) :
    |(∫ x,f x^m ∂μ)-1|≤(m:ℝ)*(ε*(1+∫ x,f x^(2*(m-1)) ∂μ)+
      (∫ x,(f x-1)^2 ∂μ)/(4*ε)) := by
  let g (x : Ω) := f x^m-1
  let h (x : Ω) := (m:ℝ)*(ε*(1+f x^(2*(m-1)))+(f x-1)^2/(4*ε))
  have hG : Integrable g μ := hM.sub (integrable_const 1)
  have hI : Integrable (fun x ↦ ε*(1+f x^(2*(m-1)))) μ :=
    ((integrable_const 1).add hH).const_mul _
  have hJ : Integrable (fun x ↦ (f x-1)^2/(4*ε)) μ := hV.div_const _
  have hBound : ∀ᵐ x ∂μ, |g x|≤h x := hPos.mono fun x hx ↦ abs_pow_sub_one_le_diskCountBound m hε hx
  calc
    _ = |∫ x,g x ∂μ| := by
      unfold g
      rw [integral_sub hM (integrable_const 1)]
      simp
    _ ≤ ∫ x,|g x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x,h x ∂μ := integral_mono_ae hG.abs ((hI.add hJ).const_mul _) hBound
    _ = _ := by
      unfold h
      rw [integral_const_mul,integral_add hI hJ,integral_const_mul,
        integral_add (integrable_const 1) hH,integral_div]
      simp

theorem tendsto_crossover_countMoment_of_bound {ι : Type*} {L : Filter ι} (m : ℕ)
    {M H V : ι → ℝ} {C : ℝ} (hC : 0≤C) (hH : ∀ᶠ i in L,H i≤C)
    (hV : Tendsto V L (𝓝 0))
    (hBound : ∀ ε : ℝ, 0<ε → ∀ᶠ i in L,
      |M i-1|≤(m:ℝ)*(ε*(1+H i)+V i/(4*ε))) :
    Tendsto M L (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  let k := (m:ℝ)+1
  let ε := δ/(2*k*(1+C))
  have hk : 0<k := by unfold k; positivity
  have hC' : 0<1+C := by positivity
  have hε : 0<ε := div_pos hδ (by positivity)
  have hThreshold : 0<2*ε*δ/k := by positivity
  have hClose := hV.eventually (Iio_mem_nhds hThreshold)
  filter_upwards [hH,hClose,hBound ε hε] with i hi hv hb
  have hv' : V i<2*ε*δ/k := hv
  rw [Real.dist_eq]
  have hI : ε*(1+H i)+V i/(4*ε)<δ/k := by
    calc
      _ ≤ ε*(1+C)+V i/(4*ε) :=
        add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hi) hε.le) le_rfl
      _ < ε*(1+C)+(2*ε*δ/k)/(4*ε) :=
        add_lt_add_of_le_of_lt le_rfl
          (div_lt_div_of_pos_right hv' (mul_pos (by norm_num : (0:ℝ)<4) hε))
      _ = _ := by
        have h1 : ε*(1+C)=δ/(2*k) := by
          unfold ε
          field_simp
        have h2 : (2*ε*δ/k)/(4*ε)=δ/(2*k) := by field_simp; ring
        rw [h1,h2]
        ring
  refine hb.trans_lt ?_
  calc
    _ ≤ (m:ℝ)*(δ/k) := mul_le_mul_of_nonneg_left hI.le (Nat.cast_nonneg _)
    _ < k*(δ/k) := mul_lt_mul_of_pos_right (lt_add_one _) (div_pos hδ hk)
    _ = δ := by field_simp

private theorem crossover_countPow_eq_sum_descFactorial (n m : ℕ) :
    (n:ℝ)^m=∑ j ∈ Finset.range (m+1),(Nat.stirlingSecond m j:ℝ)*(n.descFactorial j:ℝ) := by
  exact_mod_cast Nat.pow_eq_sum_stirlingSecond_mul_descFactorial n m

/-- The lower ranks in the normalized power moment have an additional
inverse area factor. -/
theorem crossover_scaled_countPow_sub_descFactorial_le (n m : ℕ) {s : ℝ} (hs : 1≤s) :
    ((n:ℝ)/s)^m-(n.descFactorial m:ℝ)/s^m ≤
      (∑ j ∈ Finset.range m,(Nat.stirlingSecond m j:ℝ)*((n:ℝ)/s)^j)/s := by
  have hPos : 0<s := zero_lt_one.trans_le hs
  have hExpand := crossover_countPow_eq_sum_descFactorial n m
  rw [Finset.sum_range_succ,Nat.stirlingSecond_self,Nat.cast_one,one_mul] at hExpand
  rw [div_pow,← sub_div,hExpand,add_sub_cancel_right,Finset.sum_div,Finset.sum_div]
  apply Finset.sum_le_sum
  intro j hj
  have hj' : j<m := Finset.mem_range.mp hj
  have hS : s≤s^(m-j) := by
    simpa only [pow_one] using pow_le_pow_right₀ hs (show 1≤m-j by omega)
  have hDiff : s^m=s^j*s^(m-j) := by rw [← pow_add,Nat.add_sub_of_le hj'.le]
  have hCast : (n.descFactorial j:ℝ)≤(n:ℝ)^j := by exact_mod_cast n.descFactorial_le_pow j
  rw [mul_div_assoc,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  calc
    _ ≤ (n:ℝ)^j/s^m := div_le_div_of_nonneg_right hCast (pow_nonneg hPos.le _)
    _ = ((n:ℝ)/s)^j/s^(m-j) := by rw [div_pow,hDiff,div_div]
    _ ≤ _ := div_le_div_of_nonneg_left (pow_nonneg (div_nonneg (Nat.cast_nonneg _) hPos.le) _)
      hPos hS

theorem integral_crossover_countPow_eq_sum_descFactorial {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (n : Ω → ℕ) (m : ℕ)
    (hI : ∀ j≤m,Integrable (fun x ↦ ((n x).descFactorial j:ℝ)) μ) :
    (∫ x,(n x:ℝ)^m ∂μ)=∑ j ∈ Finset.range (m+1),
      (Nat.stirlingSecond m j:ℝ)*(∫ x,((n x).descFactorial j:ℝ) ∂μ) := by
  simp_rw [crossover_countPow_eq_sum_descFactorial]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    exact integral_const_mul _ _
  · intro j hj
    exact (hI j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).const_mul _

end NHBandPoisson
