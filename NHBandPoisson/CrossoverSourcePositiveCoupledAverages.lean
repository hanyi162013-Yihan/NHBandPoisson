module

public import NHBandPoisson.CrossoverSourcePositiveCouplingEnergy

/-! Local quadratic averages on every deterministic subset change by
order one over square root of the ring size under terminal closure. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "X[" k "]" => HermitianMatrixCoordinates k
local notation "U[" k "," n "]" => ((Fin n → X[k]) × (Fin (n+1) → X[k]))
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

private theorem source_mul_le_weighted_squares {a : ℝ} (ha : 0 < a) (x y : ℝ) :
    2 * x * y ≤ a * x^2 + a⁻¹ * y^2 := by
  apply le_of_mul_le_mul_right _ ha
  calc
    (2 * x * y) * a ≤ (a * x)^2 + y^2 := by nlinarith only [sq_nonneg (a*x-y)]
    _ = _ := by field_simp

set_option maxHeartbeats 4900000 in
theorem exists_integral_crossoverSourcePositiveCoupledAverages_le (k : ℕ)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ C ≥ (0 : ℝ), ∀ {n : ℕ}, 1 ≤ n → ∀ {q W : ℝ}, 0 ≤ q → q ≤ 1 - δ → 0 < W →
      ∀ (S : Finset (Fin (n+1))) (r s : Equiv.Perm (Fin (n+1))),
      let μ := crossoverHierarchicalFrameCoupling n q W k
      let X (z : U[k,n]) (i : Fin (n+1)) : M[k] := hermitianMatrixOfCoordinates
        (Real.sqrt W • ginibreFrameCloseCoordinates z.1 i)
      let Y (z : U[k,n]) (i : Fin (n+1)) : M[k] := hermitianMatrixOfCoordinates (Real.sqrt W • z.2 i)
      let D (z : U[k,n]) := ‖∑ i ∈ S, (X z (r i) * X z (s i) - Y z (r i) * Y z (s i))‖
      Integrable D μ ∧ (∫ z, D z ∂μ) ≤ C * Real.sqrt (n + 1 : ℝ) := by
  obtain ⟨A,hA,B,hB,hEnergy⟩ := exists_crossoverSourcePositiveCoupling_energy k hδ hδ'
  refine ⟨A+B, add_nonneg hA hB, ?_⟩
  intro n hn q W hq hBulk hW S r s μ X Y D
  obtain ⟨⟨hIE,hE⟩,hM⟩ := hEnergy hn hq hBulk hW
  let E (z : U[k,n]) := ∑ i, ‖X z i - Y z i‖^2
  let P (z : U[k,n]) := ∑ i, (‖X z i‖^2 + ‖Y z i‖^2)
  let b := Real.sqrt (n + 1 : ℝ)
  have hb : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have hPQ (i : Fin (n+1)) : Integrable (fun z ↦ ‖X z i‖^2 + ‖Y z i‖^2) μ :=
    (hM i).1.add (hM i).2.1
  have hP : Integrable P μ := integrable_finsetSum _ fun i _ ↦ hPQ i
  have hP' : (∫ z, P z ∂μ) ≤ (n + 1 : ℝ)*B := by
    calc
      _ = ∑ i, ∫ z, (‖X z i‖^2 + ‖Y z i‖^2) ∂μ := integral_finsetSum _ fun i _ ↦ hPQ i
      _ ≤ ∑ _ : Fin (n+1), B := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [integral_add (hM i).1 (hM i).2.1]
        exact (hM i).2.2
      _ = _ := by simp [nsmul_eq_mul]
  let R (z : U[k,n]) := b*E z + b⁻¹*P z
  have hR : Integrable R μ := (hIE.const_mul b).add (hP.const_mul b⁻¹)
  have hPoint (z : U[k,n]) : D z ≤ R z := by
    let e (i : Fin (n+1)) := ‖X z i - Y z i‖^2
    let x (i : Fin (n+1)) := ‖X z i‖^2
    let y (i : Fin (n+1)) := ‖Y z i‖^2
    have hLocal (i : Fin (n+1)) : ‖X z (r i) * X z (s i) - Y z (r i) * Y z (s i)‖ ≤
        b*(e (r i)+e (s i))/2 + b⁻¹*(x (s i)+y (r i))/2 := by
      have h₁ := source_mul_le_weighted_squares hb ‖X z (r i)-Y z (r i)‖ ‖X z (s i)‖
      have h₂ := source_mul_le_weighted_squares hb ‖X z (s i)-Y z (s i)‖ ‖Y z (r i)‖
      rw [show X z (r i) * X z (s i) - Y z (r i) * Y z (s i) =
        (X z (r i)-Y z (r i))*X z (s i) + Y z (r i)*(X z (s i)-Y z (s i)) by noncomm_ring]
      refine (norm_add_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
      unfold e x y
      linarith only [h₁,h₂]
    unfold D R E P
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hLocal i).trans ?_)
    have hNonneg (i : Fin (n+1)) : 0 ≤ b*(e (r i)+e (s i))/2 + b⁻¹*(x (s i)+y (r i))/2 := by
      dsimp only [e,x,y]
      positivity
    calc
      _ ≤ ∑ i : Fin (n+1), (b*(e (r i)+e (s i))/2 + b⁻¹*(x (s i)+y (r i))/2) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ ↦ hNonneg i)
      _ = b * (∑ i, e i) + (b⁻¹/2) * (∑ i, (x i + y i)) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
          Equiv.sum_comp r e, Equiv.sum_comp s e, Equiv.sum_comp s x, Equiv.sum_comp r y]
        ring
      _ ≤ _ := by
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_
          (Finset.sum_nonneg fun i _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)))
        linarith only [inv_nonneg.mpr hb.le]
  have hX (i : Fin (n+1)) : Measurable (fun z ↦ X z i) :=
    (continuous_hermitianMatrixOfCoordinates _).measurable.comp ((continuous_const_smul _).measurable.comp
      (((measurable_pi_apply i).comp measurable_ginibreFrameCloseCoordinates).comp measurable_fst))
  have hY (i : Fin (n+1)) : Measurable (fun z ↦ Y z i) :=
    (continuous_hermitianMatrixOfCoordinates _).measurable.comp ((continuous_const_smul _).measurable.comp
      ((measurable_pi_apply i).comp measurable_snd))
  have hD : Measurable D := (Finset.measurable_fun_sum _ fun i _ ↦
    ((hX (r i)).mul (hX (s i))).sub ((hY (r i)).mul (hY (s i)))).norm
  have hI : Integrable D μ := hR.mono' hD.aestronglyMeasurable <|
    ae_of_all _ fun z ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hPoint z
  refine ⟨hI,(integral_mono hI hR hPoint).trans ?_⟩
  rw [integral_add (hIE.const_mul _) (hP.const_mul _),integral_const_mul,integral_const_mul]
  calc
    _ ≤ b*A + b⁻¹*((n+1 : ℝ)*B) :=
      add_le_add (mul_le_mul_of_nonneg_left hE hb.le) (mul_le_mul_of_nonneg_left hP' (inv_nonneg.mpr hb.le))
    _ = (A+B)*b := by
      rw [← Real.sq_sqrt (by positivity : (0:ℝ) ≤ n+1)]
      change b*A + b⁻¹*(b^2*B) = _
      field_simp

end NHBandPoisson
