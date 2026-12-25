module

public import NHBandPoisson.CrossoverCompactCausalVariation
public import NHBandPoisson.CrossoverCompactStandardLogMoments
public import NHBandPoisson.CrossoverCompactStandardizedQuartic
public import NHBandPoisson.GinibreAngularBCHTrace

/-! A fixed nested inverse window has polynomial-growth variation,
and each real component of its Gaussian mean vanishes. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix.Norms.Operator ENNReal

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "V" => (Fin k×Fin k→ℝ)

theorem norm_ginibreCausalFilterWindow_le_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (a : ℝ) (K N : ℕ) (x : Fin m→E) (i : Fin m) {R : ℝ}
    (hR : 0≤R) (hx : ∀ j,‖x j‖≤R) :
    ‖ginibreCausalFilterWindow a K N x i‖≤(∑ d∈Finset.Ico K N,|a|^d)*R := by
  unfold ginibreCausalFilterWindow
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_pow]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (abs_nonneg _) _)
  unfold ginibreCausalLag
  split_ifs
  · exact hx _
  · simpa only [norm_zero] using hR

theorem norm_crossoverAngularMixedCubicVariation_le (hk : 0<k)
    (X Y A B : M) {R S : ℝ} (hR : 0≤R) (hS : 0≤S)
    (hX : ‖X‖≤R) (hY : ‖Y‖≤R) (hA : ‖A‖≤S) (hB : ‖B‖≤S) :
    ‖crossoverAngularMixedCubicVariation X Y A B‖≤6*(k:ℝ)*S*R^2 := by
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  have hXY : ‖Y*X+X*Y‖≤2*R^2 :=
    (norm_add_le _ _).trans ((add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul hY hX (norm_nonneg _) hR))
      ((norm_mul_le _ _).trans (mul_le_mul hX hY (norm_nonneg _) hR))).trans_eq (by ring))
  have hX₂ : ‖X^2‖≤R^2 := (norm_pow_le' X (by decide : 0<(2:ℕ))).trans
    (pow_le_pow_left₀ (norm_nonneg _) hX 2)
  have hY₂ : ‖Y^2‖≤R^2 := (norm_pow_le' Y (by decide : 0<(2:ℕ))).trans
    (pow_le_pow_left₀ (norm_nonneg _) hY 2)
  have hTr (C D : M) {b c : ℝ} (hC : ‖C‖≤b) (hD : ‖D‖≤c) (hb : 0≤b) :
      ‖(C*D).trace‖≤(k:ℝ)*(b*c) :=
    (norm_trace_le_card_mul_ginibreMatrixOperatorNorm _).trans
      (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans (mul_le_mul hC hD (norm_nonneg _) hb)) (Nat.cast_nonneg _))
  have h₁ := hTr A (Y^2) hA hY₂ hS
  have h₂ := hTr B (Y*X+X*Y) hB hXY hS
  have h₃ := hTr A (Y*X+X*Y) hA hXY hS
  have h₄ := hTr B (X^2) hB hX₂ hS
  unfold crossoverAngularMixedCubicVariation
  exact (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)) h₄).trans_eq (by ring))

theorem exists_norm_crossoverCompactCausalVariation_le (hk : 0<k) (a b : ℝ) (N : ℕ) :
    ∃ D : ℝ,0≤D ∧ ∀ x : Fin (2*N+1)→V,
      ‖crossoverCompactCausalVariation a b N x‖≤D*∑ j,‖x j‖^4 := by
  let w := |b| *(∑ d∈Finset.Ico 0 N,|a|^d)
  let C := w*(k:ℝ)^2
  let D := 6*(k:ℝ)*w*C^4
  have hw : 0≤w := mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) _)
  have hC : 0≤C := by dsimp only [C]; positivity
  have hD : 0≤D := by dsimp only [D]; positivity
  refine ⟨D,hD,?_⟩
  intro x
  let Y := crossoverCompactCausalFilteredMatrix a b N x
  let Q := crossoverCompactCausalFilteredBCH a b N x
  let r := ‖x‖
  have hY (i : Fin (2*N+1)) : ‖Y i‖≤C*r := by
    dsimp only [Y,crossoverCompactCausalFilteredMatrix]
    rw [norm_smul,Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (norm_ginibreCausalFilterWindow_le_sum
      a 0 N _ i (show 0≤(k:ℝ)^2*r by positivity) ?_) (abs_nonneg _)).trans_eq ?_
    · exact fun j ↦ (norm_crossoverCompactFrobeniusCoordinates_le (x j)).trans
        (mul_le_mul_of_nonneg_left (norm_le_pi_norm x j) (sq_nonneg _))
    · dsimp only [C,w]; ring
  have hQ (i : Fin (2*N+1)) : ‖Q i‖≤w*C^2*r^2 := by
    change ‖b • ginibreCausalFilterWindow a 0 N (fun j ↦
      ginibreAngularBCHCommutator (Y (ginibreLinePrevious j)) (Y j)) i‖≤_
    rw [norm_smul,Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (norm_ginibreCausalFilterWindow_le_sum
      a 0 N _ i (sq_nonneg (C*r)) ?_) (abs_nonneg _)).trans_eq ?_
    · exact fun j ↦ norm_ginibreAngularBCHCommutator_le _ _ (hY _) (hY j)
    · dsimp only [w]; ring
  change ‖crossoverAngularMixedCubicVariation (Y _) (Y _) (-(Q _)) (-(Q _))‖≤_
  have h := norm_crossoverAngularMixedCubicVariation_le hk (Y (ginibreLinePrevious (Fin.last (2*N))))
    (Y (Fin.last (2*N))) (-(Q (ginibreLinePrevious (Fin.last (2*N))))) (-(Q (Fin.last (2*N))))
    (R:=C*r) (S:=w*C^2*r^2) (by positivity) (by positivity)
    (hY _) (hY _) (by rw [norm_neg]; exact hQ _) (by rw [norm_neg]; exact hQ _)
  have hMax : r^4≤∑ j,‖x j‖^4 := by
    obtain ⟨j,hj⟩ := (IsGreatest.pi_norm x).1
    change ‖x‖^4≤_
    rw [← hj]
    exact Finset.single_le_sum (fun j _ ↦ pow_nonneg (norm_nonneg (x j)) _) (Finset.mem_univ j)
  refine (h.trans_eq (show 6*(k:ℝ)*(w*C^2*r^2)*(C*r)^2=D*r^4 by dsimp only [D]; ring)).trans ?_
  exact mul_le_mul_of_nonneg_left hMax hD

theorem integrable_crossoverCompactCausalVariation_gaussian
    (hk : 0<k) (a b : ℝ) (N : ℕ) :
    let γ := Measure.pi (fun _ : Fin k×Fin k ↦ gaussianReal 0 1)
    let P := Measure.pi (fun _ : Fin (2*N+1) ↦ γ)
    Integrable (crossoverCompactCausalVariation (k:=k) a b N) P := by
  intro γ P
  obtain ⟨D,hD,hBd⟩ := exists_norm_crossoverCompactCausalVariation_le hk a b N
  have h0 : MemLp (id : V→V) 4 γ := memLp_id_gaussianPi (by norm_num)
  have h1 (i : Fin (2*N+1)) : Integrable (fun x : Fin (2*N+1)→V ↦ ‖x i‖^4) P := by
    have h := h0.comp_measurePreserving (measurePreserving_eval (fun _ : Fin (2*N+1) ↦ γ) i)
    exact h.integrable_norm_pow' (p:=4)
  exact ((integrable_finsetSum _ fun i _ ↦ h1 i).const_mul D).mono'
      (continuous_crossoverCompactCausalVariation a b N).aestronglyMeasurable (ae_of_all _ hBd)

end NHBandPoisson
