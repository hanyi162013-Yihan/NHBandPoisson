module

public import NHBandPoisson.CrossoverSourceCompactNonlinearQuadratic
public import NHBandPoisson.CrossoverSourceCompactLogTube
public import NHBandPoisson.GinibreCyclicChartInverseMap

/-! The full compact source quadratic cancels for the nonlinear
regular-chart inverse after the moving log tube controls its cubic error. -/

@[expose] public noncomputable section

open Matrix Filter MeasureTheory Set
open scoped Matrix.Norms.L2Operator Topology ENNReal

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "H[" k "]" => complexUnitaryHaar (Fin k)

open scoped Matrix.Norms.Elementwise in
private theorem crossoverSource_entryNorm_le_operator {k : ℕ} (A : M[k]) :
    ‖fun i b : Fin k ↦ A i b‖ ≤ ginibreMatrixOperatorNorm A := norm_le_ginibreMatrixOperatorNorm A

open scoped Matrix.Norms.Operator in
private theorem crossoverSource_operatorNorm_nonneg {k : ℕ} (A : M[k]) :
    0 ≤ ginibreMatrixOperatorNorm A := norm_nonneg _

set_option maxHeartbeats 9500000 in
theorem tendsto_measureReal_norm_crossoverSourceCompactDecodedTraceZero_gt
    (k : ℕ) (hk : 0 < k) {T qMax m A : ℝ} (hT : 0 < T)
    (hqMax₀ : 0 ≤ qMax) (hqMax : qMax < 1) (hm₀ : 0 ≤ m) (hm : m < 1) (hA : 0 < A)
    (l : ℕ → ℕ) (hl : Tendsto l atTop atTop)
    (t : ℕ → ℝ) (ht : ∀ j, 0 < t j) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun j ↦ (l j + 2 : ℝ) * t j) atTop (𝓝 T))
    (q : ℕ → ℝ) (hq : ∀ j, q j ∈ Icc (0 : ℝ) qMax)
    (ζ : G[k] → M[k]) (hζ : Measurable ζ) (hHerm : ∀ v, (ζ v).IsHermitian)
    (hConj : ∀ u v, ζ (u * v * u⁻¹) = u.val * ζ v * u.valᴴ)
    (hMom : open scoped Matrix.Norms.Operator in ∀ n : ℕ, 0 < n → ∃ C ≥ 0, ∀ t : ℝ, 0 < t → t ≤ 1 →
      let η := H[k].withDensity (ginibreSpectralHeatKernel k t)
      MemLp ζ (n : ℝ≥0∞) η ∧ eLpNorm ζ (n : ℝ≥0∞) η ≤ ENNReal.ofReal (C * Real.sqrt t)) :
    let L j := 1 + l j
    let ν j := ginibreSpectralHeatBridge k (t j) (L j)
    let p (j : ℕ) : Fin (L j + 1) → Fin (L j + 1) := (finRotate (L j + 1)).symm
    let a j := ginibreAngularIncrementWeight (q j)
    let b j := 1 - a j
    ∀ (ξ : ∀ j, (Fin (L j + 1) → G[k]) → Fin (L j + 1) → M[k]),
    (∀ j x, ginibreCyclicIncrementTransfer (p j) (a j) (b j) (ξ j x) = ζ ∘ x) →
    (open scoped Matrix.Norms.Operator in ∀ j x i, ‖ξ j x i‖ ≤
      A * ginibreGeometricMemory (p j) m (fun v ↦ ‖ζ (x v)‖) i) →
    ∀ (u : ∀ j, (Fin (L j + 1) → G[k]) → C(unitInterval, M[k]))
      (s : ∀ j, Fin (L j + 1) → unitInterval),
    (∀ j x i, IsUnit (u j x (s j i))) →
    (∀ c > 0, ∃ B : Set C(unitInterval, M[k]), IsCompact B ∧
      (∀ v ∈ B, ∀ y, IsUnit (v y)) ∧ ∀ᶠ j in atTop, (ν j).real {x | u j x ∉ B} ≤ c) →
    ∀ (D : M[k]), D.trace = 0 →
    let Q j (x : Fin (L j + 1) → G[k]) := ∑ i,
      u j x (s j i) * crossoverSourceAngularInverseQuadratic (ξ j x (p j i)) (ξ j x i) * (u j x (s j i))⁻¹
    ∀ ε > 0, Tendsto (fun j ↦ (ν j).real {x | ε < ‖(D * Q j x).trace‖}) atTop (𝓝 0) := by
  intro L ν p a b ξ hTr hMem u s hu hPath D hD Q ε hε
  let : ∀ j, IsProbabilityMeasure (ν j) := fun j ↦
    isProbabilityMeasure_ginibreSpectralHeatBridge k (ht j) _
  have hL : Tendsto L atTop atTop := tendsto_atTop_mono (fun j ↦ by unfold L; omega) hl
  have hTime' : Tendsto (fun j ↦ (L j + 1 : ℝ) * t j) atTop (𝓝 T) := by
    refine hTime.congr fun j ↦ ?_
    unfold L
    push_cast
    ring
  obtain ⟨ρ, hρ, hRat⟩ := exists_ginibreAngularIncrementWeight_uniform_ratio hqMax₀ hqMax
  let r := max (1 / 2 : ℝ) ρ
  have hr₀ : 0 < r := (by norm_num : 0 < (1 / 2 : ℝ)).trans_le (le_max_left _ _)
  have hr : r < 1 := max_lt_iff.mpr ⟨by norm_num, hρ.2⟩
  have hCoef : ∀ᶠ j in atTop, 1 / 2 ≤ b j ∧ |-a j / b j| ≤ r := .of_forall fun j ↦
    ⟨(ginibreAngularIncrementWeight_contracts (q j) (hq j).1 ((hq j).2.trans_lt hqMax)).1,
      (hRat (q j) (hq j)).trans (le_max_right _ _)⟩
  obtain ⟨C₂, hC₂, hMom₂⟩ := hMom 2 (by decide)
  obtain ⟨C₄, hC₄, hMom₄⟩ := hMom 4 (by decide)
  obtain ⟨C₄₀, hC₄₀, hMom₄₀⟩ := hMom 40 (by decide)
  let Z j (x : Fin (L j + 1) → G[k]) :=
    ginibreCyclicLinearFilterInverse (p j) (a j) (b j) (L j + 1) (ζ ∘ x)
  let V j (x : Fin (L j + 1) → G[k]) := ∑ i,
    u j x (s j i) * crossoverSourceAngularInverseQuadratic (Z j x (p j i)) (Z j x i) * (u j x (s j i))⁻¹
  have hV : Tendsto (fun j ↦ (ν j).real {x | ε / 2 < ‖(D * V j x).trace‖}) atTop (𝓝 0) := by
    have hStd₂ : open scoped Matrix.Norms.Operator in ∀ t : ℝ, 0 < t → t ≤ 1 →
        let η := H[k].withDensity (ginibreSpectralHeatKernel k t)
        MemLp ζ 2 η ∧ eLpNorm ζ 2 η ≤ ENNReal.ofReal (C₂ * Real.sqrt t) := by
      simpa only [Nat.cast_ofNat] using hMom₂
    have hStd₄ : open scoped Matrix.Norms.Operator in ∀ t : ℝ, 0 < t → t ≤ 1 →
        let η := H[k].withDensity (ginibreSpectralHeatKernel k t)
        MemLp ζ 4 η ∧ eLpNorm ζ 4 η ≤ ENNReal.ofReal (C₄ * Real.sqrt t) := by
      simpa only [Nat.cast_ofNat] using hMom₄
    have h := tendsto_measureReal_norm_crossoverSourceCompactFullFilterTraceZero_gt
      k hT L hL t ht ht₀ hTime' a b hr₀ hr hCoef ζ hζ hHerm hConj hC₂ hC₄ hStd₂ hStd₄
      u s hu hPath D hD (ε / 2) (half_pos hε)
    apply h.congr
    intro j
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq]
    apply Iff.of_eq
    apply congrArg (fun S : M[k] ↦ ε / 2 < ‖(D * S).trace‖)
    unfold V
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [crossoverSourceCompactAdjacentScore_physical (ht j) (p j) (a j) (b j) (L j + 1) ζ hHerm]
  let Gbad j : Set (Fin (L j + 1) → G[k]) :=
    {x | ∃ i, crossoverCompactMovingLogRadius (t j) < ginibreMatrixOperatorNorm (ζ (x i))}
  have hGbad : Tendsto (fun j ↦ (ν j).real (Gbad j)) atTop (𝓝 0) := by
    exact tendsto_measureReal_crossoverSourceCompact_maxLog_of_moment k hT l t ht ht₀ hTime ζ hζ hC₄₀
      (by simpa only [Nat.cast_ofNat] using hMom₄₀)
  obtain ⟨C, δ, hC, hδ, hErr⟩ := exists_norm_crossoverSourceCompactNonlinearQuadratic_sub_le k hk hqMax₀ hqMax
  let R j := (A / (1 - m)) * crossoverCompactMovingLogRadius (t j)
  have hR : Tendsto R atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_crossoverCompactMovingLogRadius_zero t ht₀).const_mul (A / (1-m))
  have hR₃ : Tendsto (fun j ↦ (L j + 1 : ℝ) * (R j)^3) atTop (𝓝 0) := by
    have h := (tendsto_crossoverCompactMovingLogRadius_cube_zero (fun j ↦ L j + 1) t ht ht₀
      (by simpa only [Nat.cast_add, Nat.cast_one] using hTime')).const_mul ((A / (1 - m))^3)
    simpa only [R, mul_pow, Nat.cast_add, Nat.cast_one, mul_zero, zero_mul, mul_assoc, mul_left_comm, mul_comm] using h
  have hR₀ (j : ℕ) : 0 ≤ R j := mul_nonneg (div_nonneg hA.le (sub_pos.mpr hm).le)
    (crossoverCompactMovingLogRadius_pos (ht j)).le
  have hTube (j : ℕ) (x : Fin (L j + 1) → G[k]) (hx : x ∉ Gbad j) (i : Fin (L j + 1)) :
      ginibreMatrixOperatorNorm (ξ j x i) ≤ R j := by
    refine (hMem j x i).trans ?_
    have hBound (v : Fin (L j + 1)) :
        ginibreMatrixOperatorNorm (ζ (x v)) ≤ crossoverCompactMovingLogRadius (t j) :=
      le_of_not_gt fun hv ↦ hx ⟨v,hv⟩
    have hM := ginibreGeometricMemory_le_const (p j) hm₀ hm
      (fun v ↦ ginibreMatrixOperatorNorm (ζ (x v)))
      (fun v ↦ crossoverSource_operatorNorm_nonneg (ζ (x v))) hBound i
    exact (mul_le_mul_of_nonneg_left hM hA.le).trans_eq (by unfold R; ring)
  apply tendsto_order.mpr
  refine ⟨fun c hc ↦ .of_forall fun _ ↦ hc.trans_le measureReal_nonneg, ?_⟩
  intro c hc
  obtain ⟨B, hB, hMesh⟩ := exists_crossoverSource_mesh_of_tight_invertible_paths ν (fun j ↦ L j + 1)
    u s hPath (c / 4) (by positivity)
  obtain ⟨_, _, _, Bad, hBad⟩ := hMesh 1 zero_lt_one
  obtain ⟨E, hE, hN⟩ := exists_crossoverSource_l2Norm_le_entrywise k
  let C₀ := (k : ℝ) * ‖D‖ * (B^2 * E * C)
  have hSmall : Tendsto (fun j ↦ C₀ * ((L j + 1 : ℝ) * (R j)^3)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hR₃.const_mul C₀
  filter_upwards [hBad, hR.eventually_le_const hδ, hSmall.eventually_le_const (half_pos hε),
    hV.eventually_lt_const (show 0 < c / 4 by positivity),
    hGbad.eventually_lt_const (show 0 < c / 4 by positivity)] with j hj hRj hjSmall hjV hjG
  let Vbad := {x | ε / 2 < ‖(D * V j x).trace‖}
  have hPoint (x : Fin (L j + 1) → G[k]) (hx : x ∉ Gbad j) (hx' : x ∉ Bad j) :
      ‖(D * Q j x).trace - (D * V j x).trace‖ ≤ ε / 2 := by
    let U (i : Fin (L j + 1)) := u j x (s j i)
    let M (i : Fin (L j + 1)) := crossoverSourceAngularInverseQuadratic (ξ j x (p j i)) (ξ j x i) -
      crossoverSourceAngularInverseQuadratic (Z j x (p j i)) (Z j x i)
    have hOp (i : Fin (L j + 1)) : ginibreMatrixOperatorNorm (M i) ≤ C * (R j)^3 := by
      have h := hErr (L j) (q j) (hq j) (ξ j x) (R j) (hTube j x hx) hRj i
      simpa only [M, Z, p, a, b, hTr, ginibreMatrixOperatorNorm] using h
    have hU (i : Fin (L j + 1)) : ‖U i‖ ≤ B ∧ ‖(U i)⁻¹‖ ≤ B := ((hj.2 x hx').1 i).2
    have hM (i : Fin (L j + 1)) : ‖M i‖ ≤ E * (C * (R j)^3) :=
      (hN _).trans (mul_le_mul_of_nonneg_left ((crossoverSource_entryNorm_le_operator _).trans (hOp i)) hE.le)
    have hDiff : Q j x - V j x = ∑ i, U i * M i * (U i)⁻¹ := by
      simp only [Q, V, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [U, M, Matrix.mul_sub, Matrix.sub_mul]
    have hTerm (i : Fin (L j + 1)) : ‖U i * M i * (U i)⁻¹‖ ≤ B^2 * E * C * (R j)^3 := by
      calc
        _ ≤ (‖U i‖ * ‖M i‖) * ‖(U i)⁻¹‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ (B * (E * (C * (R j)^3))) * B :=
          mul_le_mul (mul_le_mul (hU i).1 (hM i) (norm_nonneg _) hB) (hU i).2
            (norm_nonneg _) (mul_nonneg hB (mul_nonneg hE.le (mul_nonneg hC.le (pow_nonneg (hR₀ j) _))))
        _ = _ := by ring
    have hTrace (S : M[k]) : ‖(D * S).trace‖ ≤ (k : ℝ) * ‖D‖ * ‖S‖ := by
      have hTrace' (P : M[k]) : ‖P.trace‖ ≤ (k : ℝ) * ‖P‖ :=
        (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ norm_entry_le_ginibreL2OperatorNorm P i i).trans_eq
          (by simp [nsmul_eq_mul]))
      exact (hTrace' _).trans ((mul_le_mul_of_nonneg_left (norm_mul_le D S) (Nat.cast_nonneg _)).trans_eq (by ring))
    rw [← Matrix.trace_sub, ← Matrix.mul_sub]
    refine (hTrace _).trans ?_
    rw [hDiff]
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hTerm i))
      (by positivity)).trans ?_
    simpa [C₀, nsmul_eq_mul, Nat.cast_add, mul_assoc, mul_left_comm, mul_comm] using hjSmall
  have hSub : {x | ε < ‖(D * Q j x).trace‖} ⊆ (Gbad j ∪ Bad j) ∪ Vbad := by
    intro x hx
    by_contra h
    have hG : x ∉ Gbad j := fun hg ↦ h (Or.inl (Or.inl hg))
    have hB' : x ∉ Bad j := fun hb ↦ h (Or.inl (Or.inr hb))
    have hV' : ‖(D * V j x).trace‖ ≤ ε / 2 := le_of_not_gt fun hv ↦ h (Or.inr hv)
    have hSmall' : ‖(D * Q j x).trace‖ ≤ ε := by
      rw [← sub_add_cancel ((D * Q j x).trace) ((D * V j x).trace)]
      exact (norm_add_le _ _).trans ((add_le_add (hPoint x hG hB') hV').trans_eq (add_halves _))
    exact (not_lt_of_ge hSmall') hx
  calc
    _ ≤ (ν j).real ((Gbad j ∪ Bad j) ∪ Vbad) := measureReal_mono hSub
    _ ≤ (ν j).real (Gbad j) + (ν j).real (Bad j) + (ν j).real Vbad :=
      (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)
    _ < c := by
      have hV' : (ν j).real Vbad < c / 4 := hjV
      linarith only [hjG, hj.1, hV', hc]

end NHBandPoisson
