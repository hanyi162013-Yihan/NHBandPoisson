module

public import NHBandPoisson.CosineFrequencyKernelCutoff
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The lag integral with cutoff 1/N differs from π² times the
truncated endpoint frequency energy by a bounded amount. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

def integerFrequencyCutoff (N : ℕ) : Finset ℤ := Finset.Icc (-(N:ℤ)) (N:ℤ)

theorem mem_integerFrequencyCutoff {N : ℕ} {j : ℤ} :
    j ∈ integerFrequencyCutoff N ↔ j.natAbs ≤ N := by
  rw [integerFrequencyCutoff,Finset.mem_Icc]
  omega

def truncatedFrequencyEnergy (w : ℤ → ℝ) (N : ℕ) : ℝ :=
  ∑ j ∈ integerFrequencyCutoff N, |(j:ℝ)| * w j

theorem integral_cosineSpectrum_div_sq_eq_tsum {w : ℤ → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hwS : Summable w) {D : ℝ → ℝ}
    (hSeries : ∀ t : ℝ, HasSum (fun j : ℤ ↦ cosineFrequencyDrop j t*w j) (D t))
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    (∫ t in r..1, D t/t^2) = ∑' j : ℤ, (∫ t in r..1, cosineFrequencyKernel j t)*w j := by
  let μ := volume.restrict (Ioc r (1:ℝ))
  let G (j : ℤ) (t : ℝ) := cosineFrequencyKernel j t*w j
  have hI (j : ℤ) : Integrable (G j) μ :=
    ((integrableOn_and_integral_cosineFrequencyKernel j).1.mono_set
      (fun t ht ↦ hr.trans ht.1)).mul_const _
  have hPos (j : ℤ) (t : ℝ) : 0 ≤ G j t :=
    mul_nonneg (cosineFrequencyKernel_nonneg _ _) (hw j)
  have hIval (j : ℤ) : (∫ t, ‖G j t‖ ∂μ) = (∫ t in r..1, cosineFrequencyKernel j t)*w j := by
    simp only [Real.norm_of_nonneg (hPos j _)]
    unfold μ G
    rw [intervalIntegral.integral_of_le hr',integral_mul_const]
  have hS : Summable (fun j ↦ ∫ t, ‖G j t‖ ∂μ) := by
    refine (hwS.mul_left (2/r)).of_nonneg_of_le (fun j ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun j ↦ ?_
    rw [hIval]
    exact mul_le_mul_of_nonneg_right (cosineFrequencyKernel_cutoff_bounds j hr hr').2.1 (hw j)
  have he (t : ℝ) : D t/t^2 = ∑' j, G j t := by
    have h := (hSeries t).mul_right (t^2)⁻¹
    rw [div_eq_mul_inv,← h.tsum_eq]
    apply tsum_congr
    intro j
    dsimp [G,cosineFrequencyKernel]
    rw [div_eq_mul_inv]
    ring
  rw [intervalIntegral.integral_of_le hr']
  change (∫ t, D t/t^2 ∂μ) = _
  simp_rw [he]
  rw [← integral_tsum_of_summable_integral_norm hI hS]
  apply tsum_congr
  intro j
  unfold μ G
  rw [intervalIntegral.integral_of_le hr',integral_mul_const]

theorem abs_integral_cosineSpectrum_div_sq_sub_truncatedEnergy_le
    {w : ℤ → ℝ} (hw : ∀ j, 0 ≤ w j) (hwS : Summable w) {D : ℝ → ℝ}
    (hSeries : ∀ t : ℝ, HasSum (fun j : ℤ ↦ cosineFrequencyDrop j t*w j) (D t))
    {B : ℝ} (hB : 0 ≤ B) (hDrop : ∀ t ∈ Icc (0:ℝ) 1, D t ≤ B*t)
    {N : ℕ} (hN : 0 < N) :
    |(∫ t in ((N:ℝ)⁻¹)..1, D t/t^2)-Real.pi^2*truncatedFrequencyEnergy w N| ≤
      (Real.pi^2/2+2)*B+2*(∑' j, w j) := by
  let r := (N:ℝ)⁻¹
  let s := integerFrequencyCutoff N
  let I (j : ℤ) := ∫ t in r..1, cosineFrequencyKernel j t
  let G (j : ℤ) := I j*w j
  let F (j : ℤ) := Real.pi^2*|(j:ℝ)| * w j
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hr : 0 < r := inv_pos.mpr hn
  have hr' : r ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hN)
  have hI (j : ℤ) := cosineFrequencyKernel_cutoff_bounds j hr hr'
  have hG₀ (j : ℤ) : 0 ≤ G j := mul_nonneg (hI j).1 (hw j)
  have hGS : Summable G := (hwS.mul_left (2/r)).of_nonneg_of_le hG₀
    (fun j ↦ mul_le_mul_of_nonneg_right (hI j).2.1 (hw j))
  have hJ : (∫ t in r..1, D t/t^2) = ∑' j, G j :=
    integral_cosineSpectrum_div_sq_eq_tsum hw hwS hSeries hr hr'
  have hS : Real.pi^2*truncatedFrequencyEnergy w N = ∑ j ∈ s, F j := by
    unfold truncatedFrequencyEnergy F s
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hLow : (∑ j ∈ s, F j)-(∑' j, G j) ≤ (Real.pi^2/2)*B+2*(∑' j, w j) := by
    have hSum := hGS.sum_le_tsum s (fun j _ ↦ hG₀ j)
    have hTerm (j : ℤ) : F j-G j ≤ (2*Real.pi^2*(j:ℝ)^2*r+2)*w j := by
      unfold F G
      rw [← sub_mul]
      exact mul_le_mul_of_nonneg_right (hI j).2.2.2 (hw j)
    have hSq := sum_sq_frequency_le_of_cosineDrop_linear hw hSeries hDrop hN s
      (fun j hj ↦ mem_integerFrequencyCutoff.mp hj)
    have hMass := hwS.sum_le_tsum s (fun j _ ↦ hw j)
    calc
      _ ≤ (∑ j ∈ s, F j)-(∑ j ∈ s, G j) := sub_le_sub_left hSum _
      _ ≤ ∑ j ∈ s, (2*Real.pi^2*(j:ℝ)^2*r+2)*w j := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum (fun j _ ↦ hTerm j)
      _ = (2*Real.pi^2*r)*(∑ j ∈ s, (j:ℝ)^2*w j)+2*(∑ j ∈ s, w j) := by
        simp only [Finset.mul_sum,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ ≤ (2*Real.pi^2*r)*(B*(N:ℝ)/4)+2*(∑' j, w j) :=
        add_le_add (mul_le_mul_of_nonneg_left hSq (by positivity))
          (mul_le_mul_of_nonneg_left hMass (by norm_num))
      _ = _ := by dsimp [r]; field_simp [hn.ne']; ring
  have hHigh : (∑' j, G j)-(∑ j ∈ s, F j) ≤ 2*B := by
    let X (j : ℤ) := if j ∈ s then F j else 0
    let Y (j : ℤ) := if N < j.natAbs then w j else 0
    have hXS : Summable X := summable_of_ne_finset_zero (s := s) (fun j hj ↦ ite_eq_right hj)
    have hYS : Summable Y := hwS.of_nonneg_of_le (fun j ↦ by by_cases h : N < j.natAbs <;> simp [Y,h,hw j])
      (fun j ↦ by by_cases h : N < j.natAbs <;> simp [Y,h,hw j])
    have hX : (∑' j, X j) = ∑ j ∈ s, F j := by
      rw [tsum_eq_sum (s := s) (fun j hj ↦ ite_eq_right hj)]
      exact Finset.sum_congr rfl fun j hj ↦ ite_eq_left hj
    have hY : (∑' j, Y j) ≤ B/(N:ℝ) := tsum_frequency_tail_le_of_cosineDrop_linear hw hwS hSeries hDrop hN
    have hTerm (j : ℤ) : G j ≤ X j+(2/r)*Y j := by
      by_cases hj : j ∈ s
      · have he : ¬ N < j.natAbs := not_lt_of_ge (mem_integerFrequencyCutoff.mp hj)
        simpa only [X,Y,ite_eq_left hj,ite_eq_right he,mul_zero,add_zero] using
          mul_le_mul_of_nonneg_right (hI j).2.2.1 (hw j)
      · have he : N < j.natAbs := lt_of_not_ge (fun h ↦ hj (mem_integerFrequencyCutoff.mpr h))
        simpa only [X,Y,ite_eq_right hj,ite_eq_left he,zero_add] using
          mul_le_mul_of_nonneg_right (hI j).2.1 (hw j)
    have h := hGS.tsum_le_tsum hTerm (hXS.add (hYS.mul_left _))
    rw [hXS.tsum_add (hYS.mul_left _),tsum_mul_left,hX] at h
    apply (sub_le_iff_le_add).mpr
    refine h.trans ?_
    calc
      _ ≤ (∑ j ∈ s, F j)+(2/r)*(B/(N:ℝ)) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hY (by positivity)) _
      _ = _ := by dsimp [r]; field_simp [hn.ne']; ring
  have hW : 0 ≤ ∑' j, w j := tsum_nonneg hw
  rw [hJ,hS,abs_le]
  constructor
  · have hBound : (Real.pi^2/2)*B+2*(∑' j, w j) ≤ (Real.pi^2/2+2)*B+2*(∑' j, w j) := by
      calc
        _ ≤ (Real.pi^2/2)*B+2*(∑' j, w j)+2*B := le_add_of_nonneg_right (by positivity)
        _ = _ := by ring
    simpa only [neg_sub] using neg_le_neg (hLow.trans hBound)
  · refine hHigh.trans ?_
    calc
      _ ≤ 2*B+((Real.pi^2/2)*B+2*(∑' j, w j)) := le_add_of_nonneg_right (by positivity)
      _ = _ := by ring

end NHBandPoisson
