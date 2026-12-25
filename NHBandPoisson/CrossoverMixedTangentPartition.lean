module

public import NHBandPoisson.GinibreFrameTangentNormalization

/-! Comparing the positive and angular tangent normalizers when
their two bulk energies differ in a mixed pin and test. -/

@[expose] public noncomputable section

open scoped BigOperators ENNReal

namespace NHBandPoisson

private theorem abs_log_sub_le_of_lower_bound {c x y : ℝ} (hc : 0<c) (hx : c≤x) (hy : c≤y) :
    |Real.log x-Real.log y|≤|x-y|/c := by
  have hBound (a b : ℝ) (ha : c≤a) (hb : c≤b) :
      Real.log a-Real.log b≤|a-b|/c := by
    have ha₀ := hc.trans_le ha
    have hb₀ := hc.trans_le hb
    rw [← Real.log_div ha₀.ne' hb₀.ne']
    calc
      _ ≤ a/b-1 := Real.log_le_sub_one_of_pos (div_pos ha₀ hb₀)
      _ = (a-b)/b := by rw [sub_div,div_self hb₀.ne']
      _ ≤ |a-b|/b := div_le_div_of_nonneg_right (le_abs_self _) hb₀.le
      _ ≤ |a-b|/c := div_le_div_of_nonneg_left (abs_nonneg _) hc hb
  refine abs_le.mpr ⟨?_,hBound x y hx hy⟩
  have h := hBound y x hy hx
  rw [abs_sub_comm] at h
  linarith

theorem abs_log_ginibreTangentFourierDeterminant_sub_le {δ q q' : ℝ}
    (hδ : 0<δ) (hq : 0≤q) (hq' : 0≤q') (hBulk : q≤1-δ) (hBulk' : q'≤1-δ)
    (n : ℕ) :
    |Real.log (ginibreTangentFourierDeterminant n q')-
      Real.log (ginibreTangentFourierDeterminant n q)|≤
      2*(n:ℝ)*|q'-q|/min (2/3) (2*δ) := by
  let c := min (2/3:ℝ) (2*δ)
  let P (j : ℕ) := cycleAveragingFourierValue (n+1) (j+1)
  let G (t : ℝ) (j : ℕ) := 1+(1-2*t)*P j
  have hc : 0<c := lt_min (by norm_num) (by positivity)
  have hG (t : ℝ) (ht : 0≤t) (ht' : t≤1-δ) (j : ℕ) : c≤G t j :=
    (cycleAveraging_massive_factor_bounds hδ ht ht' (n+1) (j+1)).1
  have hP (j : ℕ) : |P j|≤1 := by
    obtain ⟨hlo,hhi⟩ := cycleAveragingFourierValue_mem (n+1) (j+1)
    exact abs_le.mpr ⟨by unfold P; linarith only [hlo],hhi⟩
  have hDiff (j : ℕ) : |G q' j-G q j|≤2*|q'-q| := by
    have hE : G q' j-G q j=-(2*(q'-q))*P j := by unfold G; ring
    rw [hE,abs_mul,abs_neg,abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
    exact mul_le_of_le_one_right (by positivity) (hP j)
  have hLog (t : ℝ) (ht : 0≤t) (ht' : t≤1-δ) :
      Real.log (ginibreTangentFourierDeterminant n t) =
        Real.log (∏ j ∈ Finset.range n,(1-P j)) + ∑ j ∈ Finset.range n,Real.log (G t j) := by
    have hA (j : ℕ) (hj : j∈Finset.range n) : 0<1-P j :=
      one_sub_cycleAveragingFourierValue_pos (Nat.succ_pos _) (by have := Finset.mem_range.mp hj; omega)
    unfold ginibreTangentFourierDeterminant
    change Real.log (∏ j ∈ Finset.range n,(1-P j)*G t j)=_
    rw [Finset.prod_mul_distrib,Real.log_mul (Finset.prod_pos hA).ne'
      (Finset.prod_pos (fun j _ ↦ hc.trans_le (hG t ht ht' j))).ne',
      Real.log_prod (fun j _ ↦ (hc.trans_le (hG t ht ht' j)).ne')]
  rw [hLog q' hq' hBulk',hLog q hq hBulk,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ Finset.range n,|Real.log (G q' j)-Real.log (G q j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range n,2*|q'-q|/c := Finset.sum_le_sum fun j _ ↦
      (abs_log_sub_le_of_lower_bound hc (hG q' hq' hBulk' j) (hG q hq hBulk j)).trans
        (div_le_div_of_nonneg_right (hDiff j) hc.le)
    _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,c]; ring

/-- The mixed-source scalar tangent normalizers have a logarithmic
ratio bounded by the number of free increments times the energy difference. -/
theorem abs_log_ginibreScalarTangentPartition_sub_le {δ q q' W : ℝ}
    (hδ : 0<δ) (hδ₁ : δ≤1) (hq : 0≤q) (hq' : 0≤q')
    (hBulk : q≤1-δ) (hBulk' : q'≤1-δ) (hW : 0<W) (n : ℕ) :
    |Real.log (ginibreScalarTangentPartition n q' W).toReal -
      Real.log (ginibreScalarTangentPartition n q W).toReal| ≤
      (n:ℝ)*|q'-q|/min (2/3) (2*δ) := by
  have hLog (t : ℝ) (ht : 0≤t) (ht' : t≤1-δ) :
      Real.log (ginibreScalarTangentPartition n t W).toReal =
        -1/2*Real.log (ginibreTangentFourierDeterminant n t) +
        (Real.log (n+1))/2 + (n:ℝ)*Real.log (Real.sqrt (2*Real.pi/W)) := by
    have hD := ginibreTangentFourierDeterminant_pos ht hδ hδ₁ ht' n
    have hn : 0<(n+1:ℝ) := by positivity
    have hπ : 0<Real.sqrt (2*Real.pi/W) := Real.sqrt_pos.mpr (by positivity)
    rw [ginibreScalarTangentPartition_eq_pinnedDet ht hδ hδ₁ ht' hW,det_ginibrePinnedTangentHessian,
      ENNReal.toReal_ofReal (by positivity),
      Real.log_mul (inv_ne_zero (Real.sqrt_pos.mpr (div_pos hD hn)).ne') (pow_ne_zero _ hπ.ne'),
      Real.log_inv,Real.log_sqrt (div_nonneg hD.le hn.le),Real.log_div hD.ne' hn.ne',Real.log_pow]
    ring
  rw [hLog q' hq' hBulk',hLog q hq hBulk]
  rw [show -1/2*Real.log (ginibreTangentFourierDeterminant n q') + Real.log (n+1)/2 +
    (n:ℝ)*Real.log (Real.sqrt (2*Real.pi/W)) -
    (-1/2*Real.log (ginibreTangentFourierDeterminant n q) + Real.log (n+1)/2 +
    (n:ℝ)*Real.log (Real.sqrt (2*Real.pi/W))) =
    (-1/2)*(Real.log (ginibreTangentFourierDeterminant n q') -
      Real.log (ginibreTangentFourierDeterminant n q)) by ring,abs_mul,show |(-1/2:ℝ)|=1/2 by norm_num]
  refine (mul_le_mul_of_nonneg_left
    (abs_log_ginibreTangentFourierDeterminant_sub_le hδ hq hq' hBulk hBulk' n)
    (by norm_num : (0:ℝ)≤1/2)).trans_eq ?_
  ring

end NHBandPoisson
