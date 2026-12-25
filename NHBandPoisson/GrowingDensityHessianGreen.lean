module

public import NHBandPoisson.CrossoverScalarARPrecision
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Order

/-! The explicit inverse of the homogeneous increment Hessian in the
growing-width density proof. -/

@[expose] public noncomputable section

open Filter Set
open scoped BigOperators

namespace NHBandPoisson

def growingDensityHessian (q : ℝ) (x : ℤ → ℝ) (i : ℤ) : ℝ :=
  (2*(2-q)/9)*x i + ((1-2*q)/9)*x (i-1) + ((1-2*q)/9)*x (i+1)

def growingDensityHessianGreen (q : ℝ) (i : ℤ) : ℝ :=
  ((crossoverScalarARParameter q)^i.natAbs) /
    (crossoverScalarARScale q*(1-(crossoverScalarARParameter q)^2))

private theorem geometricHessian_impulse (r : ℝ) (i : ℤ) :
    (1+r^2)*r^i.natAbs - r*(r^(i-1).natAbs+r^(i+1).natAbs) =
      if i=0 then 1-r^2 else 0 := by
  cases i with
  | ofNat n =>
    cases n with
    | zero => norm_num; ring
    | succ n =>
      change (1+r^2)*r^((n+1:ℕ):ℤ).natAbs -
        r*(r^(((n+1:ℕ):ℤ)-1).natAbs+r^(((n+1:ℕ):ℤ)+1).natAbs) =
        if ((n+1:ℕ):ℤ)=0 then 1-r^2 else 0
      have h₀ : ((n+1:ℕ):ℤ) ≠ 0 := by omega
      have h₁ : (((n+1:ℕ):ℤ)-1).natAbs=n := by omega
      have h₂ : (((n+1:ℕ):ℤ)+1).natAbs=n+2 := by omega
      simp only [Int.natAbs_natCast,h₁,h₂,ite_eq_right h₀,pow_succ]
      ring
  | negSucc n =>
    have h₀ : Int.negSucc n ≠ 0 := by omega
    have h₁ : (Int.negSucc n - 1).natAbs=n+2 := by omega
    have h₂ : (Int.negSucc n + 1).natAbs=n := by omega
    simp only [Int.natAbs_negSucc,h₁,h₂,ite_eq_right h₀,pow_succ]
    ring

theorem growingDensityHessianGreen_impulse {q δ : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ)
    (hδ₁ : δ ≤ 1) (hqδ : q ≤ 1-δ) (i : ℤ) :
    growingDensityHessian q (growingDensityHessianGreen q) i = if i=0 then 1 else 0 := by
  let b := crossoverScalarARScale q
  let r := crossoverScalarARParameter q
  obtain ⟨hb,hr,hdiag,hoff⟩ := crossoverScalarAR_coefficients hq hδ hδ₁ hqδ
  have hB : 0 < b := (by norm_num : (0:ℝ)<1/9).trans_le hb
  have hR : |r| < 1 := hr.trans_lt (sub_lt_self _ (half_pos hδ))
  have hD : 0 < 1-r^2 := by
    have h := pow_lt_one₀ (abs_nonneg r) hR (by decide : (2:ℕ)≠0)
    rw [sq_abs] at h
    linarith
  have hP : b*(1-r^2) ≠ 0 := mul_ne_zero hB.ne' hD.ne'
  unfold growingDensityHessian growingDensityHessianGreen
  change (2*(2-q)/9)*(r^i.natAbs/(b*(1-r^2))) +
    ((1-2*q)/9)*(r^(i-1).natAbs/(b*(1-r^2))) +
    ((1-2*q)/9)*(r^(i+1).natAbs/(b*(1-r^2))) = _
  rw [← hdiag,← hoff]
  calc
    _ = (b*((1+r^2)*r^i.natAbs-r*(r^(i-1).natAbs+r^(i+1).natAbs)))/(b*(1-r^2)) := by
      ring
    _ = _ := by
      rw [geometricHessian_impulse]
      split_ifs <;> simp [hP]

theorem abs_growingDensityHessianGreen_le {q δ : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ)
    (hδ₁ : δ ≤ 1) (hqδ : q ≤ 1-δ) (i : ℤ) :
    |growingDensityHessianGreen q i| ≤ (18/δ)*(1-δ/2)^i.natAbs := by
  let b := crossoverScalarARScale q
  let r := crossoverScalarARParameter q
  obtain ⟨hb,hr,_,_⟩ := crossoverScalarAR_coefficients hq hδ hδ₁ hqδ
  have hR₁ : |r| ≤ 1 := hr.trans (by linarith)
  have hRSq : r^2 ≤ |r| := by
    rw [← sq_abs r, pow_two]
    exact (mul_le_mul_of_nonneg_left hR₁ (abs_nonneg r)).trans_eq (mul_one _)
  have hD : δ/2 ≤ 1-r^2 := by linarith only [hRSq,hr]
  have hP : δ/18 ≤ b*(1-r^2) := by
    have h := mul_le_mul hb hD (half_pos hδ).le (by positivity : 0≤b)
    convert h using 1
    ring
  have hDen : 0 < b*(1-r^2) := (by positivity : 0<δ/18).trans_le hP
  change |r^i.natAbs/(b*(1-r^2))| ≤ _
  rw [abs_div,abs_pow,abs_of_pos hDen,div_eq_mul_inv,mul_comm]
  refine mul_le_mul ?_ (pow_le_pow_left₀ (abs_nonneg r) hr _) (by positivity) (by positivity)
  exact (inv_anti₀ (by positivity : 0<δ/18) hP).trans_eq (by field_simp)

theorem summable_norm_growingDensityHessianGreen {q δ : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ)
    (hδ₁ : δ ≤ 1) (hqδ : q ≤ 1-δ) :
    Summable (fun i ↦ ‖growingDensityHessianGreen q i‖) := by
  have hP : 0 ≤ 1-δ/2 := by linarith
  have hR : 1-δ/2 < 1 := by linarith
  have hGeom : Summable (fun n : ℕ ↦ (18/δ)*(1-δ/2)^n) :=
    (summable_geometric_of_lt_one hP hR).mul_left _
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hGeom
    simpa only [Real.norm_eq_abs,Int.natAbs_natCast] using
      abs_growingDensityHessianGreen_le hq hδ hδ₁ hqδ (n:ℤ)
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hGeom
    simpa only [Real.norm_eq_abs,Int.natAbs_neg,Int.natAbs_natCast] using
      abs_growingDensityHessianGreen_le hq hδ hδ₁ hqδ (-(n:ℤ))

theorem summable_growingDensityHessianGreen_mul_of_bounded {q δ M : ℝ} (hq : 0 ≤ q)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hqδ : q ≤ 1-δ) (s : ℤ → ℝ)
    (hs : ∀ j, |s j| ≤ M) (i : ℤ) :
    Summable (fun j ↦ growingDensityHessianGreen q (i-j)*s j) := by
  let e : ℤ ≃ ℤ :=
    ⟨fun j ↦ i-j,fun j ↦ i-j,fun j ↦ by change i-(i-j)=j; omega,
      fun j ↦ by change i-(i-j)=j; omega⟩
  have he : Summable (fun j ↦ ‖growingDensityHessianGreen q (i-j)‖) :=
    (e.summable_iff).mpr (summable_norm_growingDensityHessianGreen hq hδ hδ₁ hqδ)
  exact (he.mul_right M).of_norm_bounded (fun j ↦ by
    rw [norm_mul,Real.norm_eq_abs (s j)]
    exact mul_le_mul_of_nonneg_left (hs j) (norm_nonneg _))

/-- The exponentially summable Green function solves the homogeneous
increment equation for every bounded forcing sequence. -/
theorem growingDensityHessianGreen_convolution_rightInverse {q δ M : ℝ} (hq : 0 ≤ q)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hqδ : q ≤ 1-δ) (s : ℤ → ℝ)
    (hs : ∀ j, |s j| ≤ M) (i : ℤ) :
    growingDensityHessian q (fun k ↦ ∑' j, growingDensityHessianGreen q (k-j)*s j) i = s i := by
  let a := 2*(2-q)/9
  let b := (1-2*q)/9
  let G := growingDensityHessianGreen q
  let f (k j : ℤ) := G (k-j)*s j
  have hF (k : ℤ) : Summable (f k) :=
    summable_growingDensityHessianGreen_mul_of_bounded hq hδ hδ₁ hqδ s hs k
  have hImp (j : ℤ) : a*f i j + b*f (i-1) j + b*f (i+1) j =
      if j=i then s i else 0 := by
    have h := growingDensityHessianGreen_impulse hq hδ hδ₁ hqδ (i-j)
    change a*G (i-j)+b*G (i-j-1)+b*G (i-j+1) = _ at h
    have h₁ : i-1-j=i-j-1 := by omega
    have h₂ : i+1-j=i-j+1 := by omega
    change a*(G (i-j)*s j)+b*(G (i-1-j)*s j)+b*(G (i+1-j)*s j)=_
    rw [h₁,h₂,← show (a*G (i-j)+b*G (i-j-1)+b*G (i-j+1))*s j =
      a*(G (i-j)*s j)+b*(G (i-j-1)*s j)+b*(G (i-j+1)*s j) by ring,h]
    by_cases hj : j=i
    · simp [hj]
    · simp [hj,sub_ne_zero.mpr (Ne.symm hj)]
  change a*(∑' j,f i j)+b*(∑' j,f (i-1) j)+b*(∑' j,f (i+1) j)=_
  rw [← tsum_mul_left,← tsum_mul_left,← tsum_mul_left,← (hF i).mul_left a |>.tsum_add
    ((hF (i-1)).mul_left b),← ((hF i).mul_left a |>.add ((hF (i-1)).mul_left b)).tsum_add
      ((hF (i+1)).mul_left b)]
  simp_rw [hImp]
  exact tsum_ite_eq i (fun _ ↦ s i)

private def growingDensityHessianGreenAmplitude (q : ℝ) : ℝ :=
  (crossoverScalarARScale q*(1-(crossoverScalarARParameter q)^2))⁻¹

private theorem growingDensityHessianGreen_factor (q : ℝ) (i : ℤ) :
    growingDensityHessianGreen q i =
      growingDensityHessianGreenAmplitude q*(crossoverScalarARParameter q)^i.natAbs := by
  rw [growingDensityHessianGreen,growingDensityHessianGreenAmplitude,div_eq_mul_inv,mul_comm]

private theorem growingDensityHessianGreen_contDiff :
    ContDiffOn ℝ 1 growingDensityHessianGreenAmplitude (Set.Ioo (-1) 1) ∧
    ContDiffOn ℝ 1 crossoverScalarARParameter (Set.Ioo (-1) 1) := by
  let U : Set ℝ := Set.Ioo (-1) 1
  let b := crossoverScalarARScale
  let r := crossoverScalarARParameter
  let d (q : ℝ) := (2-q)^2-(1-2*q)^2
  have hd (q : ℝ) (hq : q∈U) : 0 < d q := by
    change -1<q ∧ q<1 at hq
    have he : d q = 3*(1-q)*(1+q) := by dsimp [d]; ring
    rw [he]
    exact mul_pos (mul_pos (by norm_num) (by linarith [hq.2])) (by linarith [hq.1])
  have hb (q : ℝ) (hq : q∈U) : 0 < b q := by
    change (0:ℝ)<(2-q+Real.sqrt (d q))/9
    have hq' : q<1 := hq.2
    linarith [Real.sqrt_nonneg (d q)]
  have hr (q : ℝ) (hq : q∈U) : |r q|<1 := by
    change |-(1-2*q)/(9*b q)|<1
    have hB : 0<9*b q := mul_pos (by norm_num) (hb q hq)
    rw [abs_div,abs_neg,abs_of_pos hB,div_lt_one hB]
    have hX : 0≤2-q := by linarith [hq.2]
    have hY : |1-2*q| < 2-q := by
      apply (pow_lt_pow_iff_left₀ (abs_nonneg _) hX (by decide : (2:ℕ)≠0)).mp
      rw [sq_abs]
      exact sub_pos.mp (hd q hq)
    change |1-2*q|<9*((2-q+Real.sqrt (d q))/9)
    linarith [Real.sqrt_nonneg (d q)]
  have hbDiff : ContDiffOn ℝ 1 b U := by
    have hD : ContDiffOn ℝ 1 d U := by dsimp [d]; fun_prop
    have hX : ContDiffOn ℝ 1 (fun q : ℝ ↦ 2-q) U := by fun_prop
    exact (hX.add (hD.sqrt (fun q hq ↦ (hd q hq).ne'))).div_const 9
  have hrDiff : ContDiffOn ℝ 1 r U := by
    have hY : ContDiffOn ℝ 1 (fun q : ℝ ↦ -(1-2*q)) U := by fun_prop
    have hB : ContDiffOn ℝ 1 (fun q ↦ 9*b q) U := contDiffOn_const.mul hbDiff
    exact hY.div hB (fun q hq ↦ mul_ne_zero (by norm_num) (hb q hq).ne')
  refine ⟨?_,hrDiff⟩
  change ContDiffOn ℝ 1 (fun q ↦ (b q*(1-r q^2))⁻¹) U
  exact ((hbDiff.mul (contDiffOn_const.sub (hrDiff.pow 2))).inv (fun q hq ↦
    mul_ne_zero (hb q hq).ne' (by
      have h := pow_lt_one₀ (abs_nonneg (r q)) (hr q hq) (by decide : (2:ℕ)≠0)
      rw [sq_abs] at h
      exact (sub_pos.mpr h).ne')))

/-- The derivative of the inverse kernel has a geometric majorant, with
one decay ratio valid for every parameter in the compact bulk interval. -/
theorem exists_abs_deriv_growingDensityHessianGreen_le {Q : ℝ} (hQ : 0 ≤ Q) (hQ' : Q < 1) :
    ∃ C > 0, ∃ η ∈ Set.Ioo (0:ℝ) 1, ∀ q ∈ Set.Icc 0 Q, ∀ i : ℤ,
      DifferentiableAt ℝ (fun x ↦ growingDensityHessianGreen x i) q ∧
      |deriv (fun x ↦ growingDensityHessianGreen x i) q| ≤ C*η^i.natAbs := by
  let A := growingDensityHessianGreenAmplitude
  let r := crossoverScalarARParameter
  let U : Set ℝ := Set.Ioo (-1) 1
  let V : Set ℝ := Set.Icc 0 Q
  let δ := 1-Q
  let ρ := 1-δ/2
  let η := (1+ρ)/2
  let t := ρ/η
  have hVU : V⊆U := by intro q hq; exact ⟨by linarith [hq.1],hq.2.trans_lt hQ'⟩
  have hδ : 0<δ := sub_pos.mpr hQ'
  have hδ₁ : δ≤1 := by unfold δ; linarith
  have hρ₀ : 0<ρ := by unfold ρ; linarith
  have hρ₁ : ρ<1 := by unfold ρ; linarith
  have hη₀ : 0<η := by unfold η; linarith
  have hρη : ρ<η := by unfold η; linarith
  have hη₁ : η<1 := by unfold η; linarith
  have ht₀ : 0<t := div_pos hρ₀ hη₀
  have ht₁ : t<1 := (div_lt_one hη₀).mpr hρη
  have htNorm : ‖t‖<1 := by rwa [Real.norm_eq_abs,abs_of_pos ht₀]
  have hPoly : Summable (fun n : ℕ ↦ ((n:ℝ)+1)*t^n) := by
    have hn := summable_pow_mul_geometric_of_norm_lt_one 1 htNorm
    have hg := summable_geometric_of_lt_one ht₀.le ht₁
    refine (hn.add hg).congr fun n ↦ ?_
    simp only [pow_one,add_mul,one_mul]
  let K := ∑' n : ℕ, ((n:ℝ)+1)*t^n
  have hK (n : ℕ) : ((n:ℝ)+1)*t^n ≤ K :=
    hPoly.le_tsum n (fun _ _ ↦ by positivity)
  have hK₀ : 0≤K := (by norm_num : (0:ℝ)≤((0:ℕ):ℝ)+1).trans (by simpa using hK 0)
  obtain ⟨hA,hr⟩ := growingDensityHessianGreen_contDiff
  have hOpen : IsOpen U := isOpen_Ioo
  have hAc : ContinuousOn A V := hA.continuousOn.mono hVU
  have hAdc : ContinuousOn (deriv A) V :=
    (hA.continuousOn_deriv_of_isOpen hOpen le_rfl).mono hVU
  have hrdc : ContinuousOn (deriv r) V :=
    (hr.continuousOn_deriv_of_isOpen hOpen le_rfl).mono hVU
  obtain ⟨B₀,hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hAc
  obtain ⟨B₁,hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hAdc
  obtain ⟨B₂,hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hrdc
  let B := max 1 (max B₀ (max B₁ B₂))
  have hB : 0<B := (by norm_num : (0:ℝ)<1).trans_le (le_max_left _ _)
  have hAbsA (q : ℝ) (hq : q∈V) : |A q|≤B := by
    exact (by simpa only [Real.norm_eq_abs] using hB₀ q hq : |A q|≤B₀).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  have hAbsDA (q : ℝ) (hq : q∈V) : |deriv A q|≤B := by
    exact (by simpa only [Real.norm_eq_abs] using hB₁ q hq : |deriv A q|≤B₁).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hAbsDR (q : ℝ) (hq : q∈V) : |deriv r q|≤B := by
    exact (by simpa only [Real.norm_eq_abs] using hB₂ q hq : |deriv r q|≤B₂).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  let C := B+B*(K/η)*B
  have hBC : B≤C := le_add_of_nonneg_right (by positivity)
  refine ⟨C,hB.trans_le hBC,η,⟨hη₀,hη₁⟩,?_⟩
  intro q hq i
  have hqδ : q≤1-δ := by unfold δ; linarith [hq.2]
  have hR : |r q|≤ρ := (crossoverScalarAR_coefficients hq.1 hδ hδ₁ hqδ).2.1
  have hDA : HasDerivAt A (deriv A q) q :=
    (((hA q (hVU hq)).contDiffAt (hOpen.mem_nhds (hVU hq))).differentiableAt (by decide)).hasDerivAt
  have hDR : HasDerivAt r (deriv r q) q :=
    (((hr q (hVU hq)).contDiffAt (hOpen.mem_nhds (hVU hq))).differentiableAt (by decide)).hasDerivAt
  simp_rw [growingDensityHessianGreen_factor]
  cases hi : i.natAbs with
  | zero =>
    simp only [pow_zero,mul_one]
    exact ⟨hDA.differentiableAt,(hAbsDA q hq).trans hBC⟩
  | succ n =>
    have hD : HasDerivAt (fun x ↦ A x*(r x)^(n+1))
        (deriv A q*(r q)^(n+1) + A q*(((n:ℝ)+1)*(r q)^n*deriv r q)) q := by
      simpa only [Nat.cast_succ,Nat.succ_sub_one] using
        hDA.fun_mul (hDR.fun_pow (n+1))
    refine ⟨hD.differentiableAt,?_⟩
    rw [hD.deriv]
    have hPower : |r q|^(n+1)≤η^(n+1) :=
      pow_le_pow_left₀ (abs_nonneg _) (hR.trans hρη.le) _
    have hN : ((n:ℝ)+1)*|r q|^n ≤ K/η*η^(n+1) := by
      calc
        _ ≤ ((n:ℝ)+1)*ρ^n := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg _) hR _) (by positivity)
        _ = (((n:ℝ)+1)*t^n)*η^n := by
          unfold t
          rw [div_pow]
          field_simp
        _ ≤ K*η^n := mul_le_mul_of_nonneg_right (hK n) (by positivity)
        _ = _ := by rw [pow_succ]; field_simp
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul,abs_pow,abs_of_nonneg (by positivity : (0:ℝ)≤(n:ℝ)+1)]
    calc
      _ ≤ B*η^(n+1)+B*((K/η*η^(n+1))*B) := by
        have hU := mul_le_mul (hAbsDA q hq) hPower (by positivity) hB.le
        have hV := mul_le_mul hN (hAbsDR q hq) (abs_nonneg _) (by positivity)
        exact add_le_add hU (mul_le_mul (hAbsA q hq) hV (by positivity) hB.le)
      _ = _ := by dsimp only [C]; ring

end NHBandPoisson
