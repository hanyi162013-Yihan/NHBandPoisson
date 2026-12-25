module

public import NHBandPoisson.ConditionalLowerTailDeficitDensityCorrection
public import NHBandPoisson.ExponentialLowerTailDeficitEnvelope

/-! An integrable bound for the scaled density error, including
thresholds that approach the moving endpoint of the deficit support. -/

@[expose] public noncomputable section

open Filter ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

private theorem deficitDensityTilt_bound {β t x : ℝ} (hβ : 0 < β) (ht : 0 ≤ t)
    (hx : 0 < x) (hx' : x < 1/2) (hv : 0 < 1-t*x) :
    let M := max 4 (8/β^2)
    let e := Real.exp (-(β/2)*t)
    let V := (1-t*x)⁻¹^2 * Real.exp ((-β*t)/(1-t*x))
    V ≤ M*e ∧
      |V-Real.exp (-β*t)| ≤ (8*t+2*β*t^2+2*t*(M+1))*e*x := by
  intro M e V
  let v := 1-t*x
  let L := Real.exp ((-β*t)/v)
  let E := Real.exp (-β*t)
  have hv' : v ≤ 1 := sub_le_self _ (mul_nonneg ht hx.le)
  have hM : 4 ≤ M := le_max_left _ _
  have hM₀ : 0 ≤ M := by linarith
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have he : 0 ≤ e := (Real.exp_pos _).le
  have heE : E ≤ e := Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hβ.le ht])
  have hL : L ≤ E := exp_adjustedCutoff_le hβ.le ht hx.le hv
  have hL₀ : 0 ≤ L := (Real.exp_pos _).le
  have hV₀ : 0 ≤ V := by unfold V; positivity
  by_cases hSmall : t*x ≤ 1/2
  · have hHalf : 1/2 ≤ v := by unfold v; linarith
    have hI : v⁻¹ ≤ 2 := by
      rw [← one_div,div_le_iff₀ hv]
      linarith
    have hI₂ : v⁻¹^2 ≤ 4 := by
      have h := pow_le_pow_left₀ (inv_nonneg.mpr hv.le) hI 2
      norm_num at h
      simpa only [v,inv_pow] using h
    have hV : V ≤ 4*E := mul_le_mul hI₂ hL hL₀ (by norm_num)
    have hA : |v⁻¹^2-1| ≤ 8*t*x := by
      have hEq : v⁻¹^2-1 = (1+v)*(t*x)*v⁻¹^2 := by
        field_simp [show v ≠ 0 from hv.ne']
        unfold v
        ring
      rw [hEq,abs_of_nonneg (by positivity)]
      have h := mul_le_mul
        (mul_le_mul_of_nonneg_right (show 1+v ≤ 2 by linarith) (mul_nonneg ht hx.le))
        hI₂ (by positivity) (by positivity)
      exact h.trans_eq (by ring)
    have hB : |L-E| ≤ (2*β*t^2*x)*E := abs_exp_adjustedCutoff_sub_le hβ.le ht hx.le hSmall
    refine ⟨hV.trans (mul_le_mul hM heE hE hM₀),?_⟩
    change |v⁻¹^2*L-E| ≤ _
    rw [show v⁻¹^2*L-E = (v⁻¹^2-1)*L+(L-E) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg hL₀]
    have hFirst := mul_le_mul hA hL hL₀ (show 0 ≤ 8*t*x by positivity)
    have hNear : 0 ≤ 8*t+2*β*t^2 := by positivity
    have hLarge : 0 ≤ 2*t*(M+1) := by positivity
    calc
      _ ≤ (8*t*x)*E+(2*β*t^2*x)*E := add_le_add hFirst hB
      _ = (8*t+2*β*t^2)*E*x := by ring
      _ ≤ (8*t+2*β*t^2+2*t*(M+1))*e*x :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (le_add_of_nonneg_right hLarge) heE hE (add_nonneg hNear hLarge)) hx.le
  · have htX : 1/2 < t*x := lt_of_not_ge hSmall
    have ht₁ : 1 ≤ t := by
      by_contra! h
      have h' := mul_lt_mul_of_pos_right h hx
      linarith
    let z := β/(2*v)
    let w := β*t/(2*v)
    have hzw : z ≤ w := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left ht₁ hβ.le
    have hExp : z^2/2 ≤ Real.exp w := by
      have h := Real.pow_div_factorial_le_exp z (show 0 ≤ z by unfold z; positivity) 2
      norm_num [Nat.factorial] at h
      exact h.trans (Real.exp_le_exp.mpr hzw)
    have hI : v⁻¹^2 ≤ (8/β^2)*Real.exp w := by
      calc
        _ = (8/β^2)*(z^2/2) := by unfold z; field_simp [hβ.ne',show v ≠ 0 from hv.ne']; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hExp (by positivity)
    have hEL : Real.exp w*L ≤ e := by
      dsimp [L]
      rw [← Real.exp_add,show w+(-β*t)/v = (-(β/2)*t)/v by
        unfold w
        field_simp [show v ≠ 0 from hv.ne']
        ring]
      exact exp_adjustedCutoff_le (show 0 ≤ β/2 by positivity) ht hx.le hv
    have hV : V ≤ M*e := by
      change v⁻¹^2*L ≤ _
      calc
        _ ≤ ((8/β^2)*Real.exp w)*L := mul_le_mul_of_nonneg_right hI hL₀
        _ = (8/β^2)*(Real.exp w*L) := by ring
        _ ≤ _ := mul_le_mul (le_max_right _ _) hEL (by positivity) hM₀
    refine ⟨hV,?_⟩
    have hSum : |V-E| ≤ (M+1)*e := by
      have h := abs_sub_le V 0 E
      simp only [sub_zero,zero_sub,abs_neg,abs_of_nonneg hV₀,abs_of_nonneg hE] at h
      exact h.trans ((add_le_add hV heE).trans_eq (by ring))
    have hTX : 1 ≤ 2*t*x := by linarith
    calc
      _ ≤ (M+1)*e := hSum
      _ ≤ ((M+1)*e)*(2*t*x) := le_mul_of_one_le_right (by positivity) hTX
      _ = (2*t*(M+1))*e*x := by ring
      _ ≤ _ := by gcongr; linarith only [show 0 ≤ 8*t+2*β*t^2 by positivity]

private theorem eventually_abs_firstSlope_bound {H : ℝ → ℝ} {C κ : ℝ}
    (hSlope : Tendsto (fun x : ℝ ↦ (H x-C)/x) (𝓝[>] (0:ℝ)) (𝓝 κ)) :
    ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), |H x-C| ≤ (|κ|+1)*x := by
  have hNear := Metric.tendsto_nhds.mp hSlope 1 zero_lt_one
  filter_upwards [hNear,show ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin]
    with x hD hx
  have hD' : |(H x-C)/x-κ| < 1 := by simpa only [Real.dist_eq] using hD
  have h := abs_sub_le ((H x-C)/x) κ 0
  simp only [sub_zero,abs_div,abs_of_pos hx] at h
  apply (div_le_iff₀ hx).mp
  nlinarith only [h,hD']

set_option maxHeartbeats 7000000 in
theorem eventually_abs_lowerTailDeficitDensity_correction_le
    {f F : ℝ → ℝ} {β C κ : ℝ} (hβ : 0 < β) (hC : 0 < C)
    (hf₀ : ∀ x ≤ 0, f x = 0)
    (hTail : Tendsto (fun x : ℝ ↦ Real.exp (β/x)*F x) (𝓝[>] (0:ℝ)) (𝓝 C))
    (hSlope : Tendsto (fun x : ℝ ↦ (Real.exp (β/x)*F x-C)/x) (𝓝[>] (0:ℝ)) (𝓝 κ))
    (hDensitySlope : Tendsto (fun x : ℝ ↦ (x^2*Real.exp (β/x)*f x-β*C)/x)
      (𝓝[>] (0:ℝ)) (𝓝 (β*κ))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), ∀ t ≥ 0,
      |(lowerTailDeficitDensity f (F x) x t-exponentialPDFReal β t)/x| ≤
        K*(1+t+t^2)*Real.exp (-(β/2)*t) := by
  let H (x : ℝ) := Real.exp (β/x)*F x
  let G (x : ℝ) := x^2*Real.exp (β/x)*f x
  let B := (|β*κ|+1)+β*(|κ|+1)
  let M := max 4 (8/β^2)
  let K₀ := 2*B/C
  let K := M*K₀+β*(8+2*β+2*(M+1))+β
  have hM : 4 ≤ M := le_max_left _ _
  have hM₀ : 0 ≤ M := by linarith
  have hK₀ : 0 ≤ K₀ := by unfold K₀ B; positivity
  have hK : 0 ≤ K := by unfold K; positivity
  have hNear : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ),
      C/2 ≤ H x ∧ |H x-C| ≤ (|κ|+1)*x ∧ |G x-β*C| ≤ (|β*κ|+1)*x := by
    have hH := hTail.eventually (Ioi_mem_nhds (half_lt_self hC))
    filter_upwards [hH,eventually_abs_firstSlope_bound hSlope,eventually_abs_firstSlope_bound hDensitySlope]
      with x hH hS hD
    exact ⟨hH.le,hS,hD⟩
  obtain ⟨r,hr,hR⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hNear
  have hX : ∀ᶠ x : ℝ in 𝓝[>] 0, x ∈ Ioo (0:ℝ) (min r (1/2)) :=
    mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨min r (1/2),lt_min hr (by norm_num),Subset.rfl⟩
  refine ⟨K,hK,?_⟩
  filter_upwards [hX] with x hx t ht
  let y := x-t*x^2
  let v := 1-t*x
  let e := Real.exp (-(β/2)*t)
  let E := Real.exp (-β*t)
  let V := v⁻¹^2*Real.exp ((-β*t)/v)
  have hY : y ≤ x := sub_le_self _ (mul_nonneg ht (sq_nonneg _))
  have hyV : y = x*v := by unfold y v; ring
  have he : 0 ≤ e := (Real.exp_pos _).le
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hE' : E ≤ e := Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hβ.le ht])
  have hRₓ := hR ⟨hx.1,hx.2.trans_le (min_le_left _ _)⟩
  have hHp : 0 < H x := (half_pos hC).trans_le hRₓ.1
  have hFp : F x ≠ 0 := fun h ↦ hHp.ne' (by simp [H,h])
  rw [abs_div,abs_of_pos hx.1,exponentialPDFReal_eq_deficitKernel,ite_eq_left ht]
  apply (div_le_iff₀ hx.1).mpr
  change |lowerTailDeficitDensity f (F x) x t-β*E| ≤ K*(1+t+t^2)*e*x
  by_cases hy : 0 < y
  · have hv : 0 < v := pos_of_mul_pos_right (hyV ▸ hy) hx.1.le
    have hRᵧ := hR ⟨hy,hY.trans_lt (hx.2.trans_le (min_le_left _ _))⟩
    have hRatio : |G y/H x-β| ≤ K₀*x := by
      rw [show G y/H x-β = (G y-β*H x)/H x by field_simp [hHp.ne'],
        abs_div,abs_of_pos hHp]
      apply (div_le_iff₀ hHp).mpr
      calc
        _ ≤ |G y-β*C|+|β*C-β*H x| := abs_sub_le _ _ _
        _ = |G y-β*C|+β*|H x-C| := by
          rw [← mul_sub,abs_mul,abs_of_pos hβ,abs_sub_comm C]
        _ ≤ (|β*κ|+1)*y+β*((|κ|+1)*x) :=
          add_le_add hRᵧ.2.2 (mul_le_mul_of_nonneg_left hRₓ.2.1 hβ.le)
        _ ≤ B*x := by
          calc
            _ ≤ (|β*κ|+1)*x+β*((|κ|+1)*x) := by gcongr
            _ = _ := by unfold B; ring
        _ = K₀*x*(C/2) := by unfold K₀; field_simp [hC.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hRₓ.1 (mul_nonneg hK₀ hx.1.le)
    obtain ⟨hV,hV'⟩ := deficitDensityTilt_bound hβ ht hx.1 (hx.2.trans_le (min_le_right _ _)) hv
    have hV₀ : 0 ≤ V := by unfold V; positivity
    rw [lowerTailDeficitDensity_factorization f β (F x) hx.1 ht hv hFp]
    change |V*(G y/H x)-β*E| ≤ _
    rw [show V*(G y/H x)-β*E = V*(G y/H x-β)+β*(V-E) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg hV₀,abs_mul,abs_of_pos hβ]
    have hL := mul_le_mul hV hRatio (abs_nonneg _) (mul_nonneg hM₀ he)
    have hR := mul_le_mul_of_nonneg_left hV' hβ.le
    refine (add_le_add hL hR).trans ?_
    change (M*e)*(K₀*x)+β*((8*t+2*β*t^2+2*t*(M+1))*e*x) ≤ _
    have hPoly : M*K₀+β*(8*t+2*β*t^2+2*t*(M+1)) ≤ K*(1+t+t^2) := by
      have h₁ : 1 ≤ 1+t+t^2 := by nlinarith [sq_nonneg t]
      have ht' : t ≤ 1+t+t^2 := by nlinarith [sq_nonneg t]
      have ht₂ : t^2 ≤ 1+t+t^2 := by linarith
      have hA := mul_le_mul_of_nonneg_left h₁ (mul_nonneg hM₀ hK₀)
      have hB := mul_le_mul_of_nonneg_left ht' (show 0 ≤ (8:ℝ) by norm_num)
      have hC := mul_le_mul_of_nonneg_left ht₂ (show 0 ≤ 2*β by positivity)
      have hD := mul_le_mul_of_nonneg_left ht' (show 0 ≤ 2*(M+1) by positivity)
      have hAll := add_le_add hA (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hB hC) hD) hβ.le)
      unfold K
      nlinarith only [hAll,mul_nonneg hβ.le (show 0 ≤ 1+t+t^2 by positivity)]
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPoly he) hx.1.le
    nlinarith only [h]
  · have hv : v ≤ 0 := by
      have h := le_of_not_gt hy
      rw [hyV] at h
      exact nonpos_of_mul_nonpos_right h hx.1
    have hTX : 1 ≤ t*x := by unfold v at hv; linarith
    rw [lowerTailDeficitDensity,ite_eq_left ht,hf₀ _ (le_of_not_gt hy),mul_zero,zero_div,
      zero_sub,abs_neg,abs_of_nonneg (mul_nonneg hβ.le hE)]
    have hKt : β*t ≤ K*(1+t+t^2) := by
      have hB : β ≤ K := by
        unfold K
        have h : 0 ≤ M*K₀+β*(8+2*β+2*(M+1)) := by positivity
        linarith
      exact mul_le_mul hB (by nlinarith [sq_nonneg t]) ht hK
    calc
      _ ≤ β*e := mul_le_mul_of_nonneg_left hE' hβ.le
      _ ≤ (β*e)*(t*x) := le_mul_of_one_le_right (by positivity) hTX
      _ = (β*t)*e*x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKt he) hx.1.le

end NHBandPoisson
