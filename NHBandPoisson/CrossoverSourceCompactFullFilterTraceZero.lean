module

public import NHBandPoisson.CrossoverSourceCompactFilteredTraceZero
public import NHBandPoisson.CrossoverSourceCompactFilterTail

/-! The compact adjacent source quadratic for the actual cyclic linear
inverse filter vanishes against a fixed traceless source, after
dependent path conjugation. -/

@[expose] public noncomputable section

open Matrix Filter MeasureTheory Set
open scoped Matrix.Norms.L2Operator Topology ENNReal

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "H[" k "]" => complexUnitaryHaar (Fin k)

set_option maxHeartbeats 7000000 in
theorem tendsto_measureReal_norm_crossoverSourceCompactFullFilterTraceZero_gt
    (k : ℕ) {T : ℝ} (hT : 0 < T) (l : ℕ → ℕ) (hl : Tendsto l atTop atTop)
    (t : ℕ → ℝ) (ht : ∀ j, 0 < t j) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun j ↦ (l j + 1 : ℝ) * t j) atTop (𝓝 T))
    (a b : ℕ → ℝ) {r : ℝ} (hr₀ : 0 < r) (hr : r < 1)
    (hCoef : ∀ᶠ j in atTop, 1 / 2 ≤ b j ∧ |-a j / b j| ≤ r)
    (ζ : G[k] → M[k]) (hζ : Measurable ζ) (hHerm : ∀ v, (ζ v).IsHermitian)
    (hConj : ∀ u v, ζ (u * v * u⁻¹) = u.val * ζ v * u.valᴴ)
    {C₂ C₄ : ℝ} (hC₂ : 0 ≤ C₂) (hC₄ : 0 ≤ C₄)
    (hMom₂ : open scoped Matrix.Norms.Operator in ∀ t : ℝ, 0 < t → t ≤ 1 →
      let η := H[k].withDensity (ginibreSpectralHeatKernel k t)
      MemLp ζ 2 η ∧ eLpNorm ζ 2 η ≤ ENNReal.ofReal (C₂ * Real.sqrt t))
    (hMom₄ : open scoped Matrix.Norms.Operator in ∀ t : ℝ, 0 < t → t ≤ 1 →
      let η := H[k].withDensity (ginibreSpectralHeatKernel k t)
      MemLp ζ 4 η ∧ eLpNorm ζ 4 η ≤ ENNReal.ofReal (C₄ * Real.sqrt t))
    (u : ∀ j, (Fin (l j + 1) → G[k]) → C(unitInterval, M[k]))
    (s : ∀ j, Fin (l j + 1) → unitInterval)
    (hu : ∀ j x i, IsUnit (u j x (s j i)))
    (hPath : ∀ q > 0, ∃ B : Set C(unitInterval, M[k]), IsCompact B ∧
      (∀ v ∈ B, ∀ y, IsUnit (v y)) ∧ ∀ᶠ j in atTop,
        (ginibreSpectralHeatBridge k (t j) (l j)).real {x | u j x ∉ B} ≤ q)
    (D : M[k]) (hD : D.trace = 0) :
    let ν j := ginibreSpectralHeatBridge k (t j) (l j)
    let p (j : ℕ) : Fin (l j + 1) → Fin (l j + 1) := (finRotate (l j + 1)).symm
    let Z j (x : Fin (l j + 1) → G[k]) := crossoverCompactStandardizedLog ζ (t j) ∘ x
    let Y j (x : Fin (l j + 1) → G[k]) :=
      ginibreCyclicLinearFilterInverse (p j) (a j) (b j) (l j + 1) (Z j x)
    let Q j (x : Fin (l j + 1) → G[k]) := ∑ i,
      u j x (s j i) * (t j • Matrix.of (crossoverSourceCompactAdjacentScore k (Y j x (p j i), Y j x i))) *
        (u j x (s j i))⁻¹
    ∀ ε > 0, Tendsto (fun j ↦ (ν j).real {x | ε < ‖(D * Q j x).trace‖}) atTop (𝓝 0) := by
  intro ν p Z Y Q ε hε
  let : ∀ j, IsProbabilityMeasure (ν j) := fun j ↦
    isProbabilityMeasure_ginibreSpectralHeatBridge k (ht j) _
  let YK K j (x : Fin (l j + 1) → G[k]) (i : Fin (l j + 1)) :=
    (b j)⁻¹ • ginibreCyclicGeometricSum (p j) (-a j / b j) K (Z j x) i
  let F := crossoverSourceCompactAdjacentScore k
  let J K j (x : Fin (l j + 1) → G[k]) := ∑ i,
    u j x (s j i) * (t j • Matrix.of (F (YK K j x (p j i), YK K j x i))) * (u j x (s j i))⁻¹
  let A K j (x : Fin (l j + 1) → G[k]) := t j * ∑ i,
    ‖F (Y j x (p j i), Y j x i) - F (YK K j x (p j i), YK K j x i)‖
  obtain ⟨C, hC, hTail⟩ := exists_eventually_integral_crossoverSourceCompactFilterTail_le
    k hT l hl t ht ht₀ hTime a b hr₀ hr hCoef ζ hζ hC₂ hMom₂
  have hα : ∀ᶠ j in atTop, |-a j / b j| ≤ 1 := hCoef.mono fun _ hj ↦ hj.2.trans hr.le
  have hβ : ∀ᶠ j in atTop, |(b j)⁻¹| ≤ 2 := hCoef.mono fun j hj ↦ by
    have hb : 0 < b j := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hj.1
    rw [abs_of_pos (inv_pos.mpr hb)]
    have h := (inv_le_inv₀ hb (by norm_num : (0 : ℝ) < 1 / 2)).mpr hj.1
    norm_num at h
    exact h
  have hFinite (K : ℕ) (d : ℝ) (hd : 0 < d) :
      Tendsto (fun j ↦ (ν j).real {x | d < ‖(D * J K j x).trace‖}) atTop (𝓝 0) :=
    tendsto_measureReal_norm_crossoverSourceCompactFilteredTraceZero_gt
      k K hT l hl t ht ht₀ hTime (fun j ↦ -a j / b j) (fun j ↦ (b j)⁻¹) hα hβ
      ζ hζ hHerm hConj hC₄ hMom₄ u s hu hPath D hD d hd
  apply tendsto_order.mpr
  refine ⟨fun q hq ↦ .of_forall fun _ ↦ hq.trans_le measureReal_nonneg, ?_⟩
  intro q hq
  obtain ⟨B, hB, hMesh⟩ := exists_crossoverSource_mesh_of_tight_invertible_paths ν (fun j ↦ l j + 1)
    u s hPath (q / 4) (by positivity)
  obtain ⟨m, cell, G, Bad, hBad⟩ := hMesh 1 zero_lt_one
  obtain ⟨E, hE, hNorm⟩ := exists_crossoverSource_l2Norm_le_entrywise k
  let β := (k : ℝ) * ‖D‖ * (B^2 * E) + 1
  have hβ₀ : 0 < β := by unfold β; positivity
  let d := (ε / 2) / β
  have hd : 0 < d := div_pos (half_pos hε) hβ₀
  have hLim := (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀.le hr).const_mul C
  have hLim' : Tendsto (fun K : ℕ ↦ C * r^K) atTop (𝓝 0) := by simpa only [mul_zero] using hLim
  obtain ⟨K, hK⟩ := (hLim'.eventually_lt_const (show 0 < d * (q / 4) by positivity)).exists
  filter_upwards [hBad, hTail K, (hFinite K (ε / 2) (half_pos hε)).eventually_lt_const
    (show 0 < q / 4 by positivity)] with j hj hA hF
  let P := {x | d < A K j x}
  let R := {x | ε / 2 < ‖(D * J K j x).trace‖}
  have hTraceNorm (M : M[k]) : ‖(D * M).trace‖ ≤ ((k : ℝ) * ‖D‖) * ‖M‖ := by
    have hT (M' : M[k]) : ‖M'.trace‖ ≤ (k : ℝ) * ‖M'‖ := by
      refine (norm_sum_le _ _).trans ?_
      exact (Finset.sum_le_sum fun i _ ↦ norm_entry_le_ginibreL2OperatorNorm M' i i).trans_eq
        (by simp [nsmul_eq_mul])
    exact (hT _).trans ((mul_le_mul_of_nonneg_left (norm_mul_le D M) (Nat.cast_nonneg _)).trans_eq
      (by ring))
  have hPoint (x : Fin (l j + 1) → G[k]) (hx : x ∉ Bad j) :
      ‖(D * Q j x).trace - (D * J K j x).trace‖ ≤ β * A K j x := by
    let W (i : Fin (l j + 1)) := F (Y j x (p j i), Y j x i) - F (YK K j x (p j i), YK K j x i)
    let U (i : Fin (l j + 1)) := u j x (s j i)
    have hU (i : Fin (l j + 1)) : ‖U i‖ ≤ B ∧ ‖(U i)⁻¹‖ ≤ B := (hj.2 x hx).1 i |>.2
    have hDiff : Q j x - J K j x = ∑ i, U i * (t j • Matrix.of (W i)) * (U i)⁻¹ := by
      simp only [Q, J, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      unfold U W
      rw [show Matrix.of (F (Y j x (p j i), Y j x i) - F (YK K j x (p j i), YK K j x i)) =
        Matrix.of (F (Y j x (p j i), Y j x i)) - Matrix.of (F (YK K j x (p j i), YK K j x i)) by rfl,
        smul_sub, Matrix.mul_sub, Matrix.sub_mul]
    have hTerm (i : Fin (l j + 1)) :
        ‖U i * (t j • Matrix.of (W i)) * (U i)⁻¹‖ ≤ (B^2 * E) * (t j * ‖W i‖) := by
      have ht' : ‖t j • Matrix.of (W i)‖ ≤ t j * (E * ‖W i‖) := by
        rw [norm_smul, Real.norm_of_nonneg (ht j).le]
        exact mul_le_mul_of_nonneg_left (hNorm _) (ht j).le
      calc
        _ ≤ (‖U i‖ * ‖t j • Matrix.of (W i)‖) * ‖(U i)⁻¹‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ (B * (t j * (E * ‖W i‖))) * B :=
          mul_le_mul (mul_le_mul (hU i).1 ht' (norm_nonneg _) hB) (hU i).2
            (norm_nonneg _) (mul_nonneg hB (mul_nonneg (ht j).le (mul_nonneg hE.le (norm_nonneg _))))
        _ = _ := by ring
    have hSum : ‖Q j x - J K j x‖ ≤ (B^2 * E) * A K j x := by
      rw [hDiff]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hTerm i).trans_eq ?_)
      simp only [A, W, Finset.mul_sum]
    rw [← Matrix.trace_sub, ← Matrix.mul_sub]
    refine (hTraceNorm _).trans ((mul_le_mul_of_nonneg_left hSum (by positivity)).trans ?_)
    have hW : 0 ≤ A K j x := mul_nonneg (ht j).le (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    unfold β
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hW
  have hInclusion : {x | ε < ‖(D * Q j x).trace‖} ⊆ (Bad j ∪ P) ∪ R := by
    intro x hx
    by_contra h
    have hBad' : x ∉ Bad j := fun hx ↦ h (Or.inl (Or.inl hx))
    have hP' : A K j x ≤ d := le_of_not_gt fun hp ↦ h (Or.inl (Or.inr hp))
    have hR' : ‖(D * J K j x).trace‖ ≤ ε / 2 := le_of_not_gt fun hr' ↦ h (Or.inr hr')
    have hHalf : β * A K j x ≤ ε / 2 :=
      (mul_le_mul_of_nonneg_left hP' hβ₀.le).trans_eq (by unfold d; field_simp)
    have hSmall : ‖(D * Q j x).trace‖ ≤ ε := by
      rw [← sub_add_cancel ((D * Q j x).trace) ((D * J K j x).trace)]
      exact (norm_add_le _ _).trans (((add_le_add ((hPoint x hBad').trans hHalf) hR')).trans_eq (add_halves _))
    exact (not_lt_of_ge hSmall) hx
  have hAP : 0 ≤ᵐ[ν j] A K j := .of_forall fun _ ↦
    mul_nonneg (ht j).le (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hMarkov := mul_meas_ge_le_integral_of_nonneg hAP hA.1 d
  have hP : (ν j).real P < q / 4 := by
    apply (mul_lt_mul_iff_right₀ hd).mp
    have hSub : P ⊆ {x | d ≤ A K j x} := fun _ hx ↦ (show d < A K j _ from hx).le
    exact ((mul_le_mul_of_nonneg_left (measureReal_mono hSub) hd.le).trans (hMarkov.trans hA.2)).trans_lt hK
  calc
    _ ≤ (ν j).real ((Bad j ∪ P) ∪ R) := measureReal_mono hInclusion
    _ ≤ (ν j).real (Bad j) + (ν j).real P + (ν j).real R :=
      (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)
    _ < q := by
      have hR : (ν j).real R < q / 4 := hF
      linarith only [hj.1, hP, hR, hq]

end NHBandPoisson
