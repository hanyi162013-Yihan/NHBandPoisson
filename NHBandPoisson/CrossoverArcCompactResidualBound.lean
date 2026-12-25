module

public import NHBandPoisson.CrossoverArcWeightedSourceComparison
public import NHBandPoisson.GinibreFlatAugmentedFlavorNorm
public import NHBandPoisson.GinibreBandedInverse
public import NHBandPoisson.SiteMinorDistanceBounds

/-! A uniform bound on the perturbed entries of the compact-chart
residual with arbitrary spatial jumps. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator BigOperators Kronecker Fin.NatCast Fin.CommRing

namespace NHBandPoisson

theorem sum_norm_ginibreRingOrdinaryWeight_le {l : ℕ} (i : Fin (l+1)) :
    (∑ j : Fin (l+1), ‖ginibreRingOrdinaryWeight i j‖) ≤ 1 := by
  let S := Finset.univ.filter (Adjacent i)
  have hS : S ⊆ ({i,i+1,i-1} : Finset (Fin (l+1))) := by
    intro j hj
    rcases (adjacent_iff_add_one i j).mp (Finset.mem_filter.mp hj).2 with h | h | h
    · simp [h]
    · simp [← h]
    · have he : j=i-1 := (eq_sub_iff_add_eq).mpr h
      simp [he]
  have hCard : S.card ≤ 3 :=
    (Finset.card_le_card hS).trans (Finset.card_insert_le _ _ |>.trans
      (Nat.succ_le_succ (Finset.card_insert_le _ _ |>.trans (by simp))))
  have hEq (j : Fin (l+1)) : ‖ginibreRingOrdinaryWeight i j‖ =
      if Adjacent i j then (1:ℝ)/3 else 0 := by
    by_cases h : Adjacent i j <;> norm_num [ginibreRingOrdinaryWeight, h, norm_div]
  simp_rw [hEq]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  change (S.card : ℝ)*(1/3) ≤ 1
  have h := (show (S.card : ℝ) ≤ 3 by exact_mod_cast hCard)
  linarith

variable {k l : ℕ}
local notation "I" => Fin (l+1)
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "J" => Fin k × Fin k
local notation "N" => Matrix J J ℂ

private theorem crossoverPinnedSourceEntry_spatial_difference
    (F : I→M) (D B : M) (a : I→ℂ) (i e : I) :
    let S := (∑ j, ginibreRingOrdinaryWeight i j • F j : M)
    crossoverPinnedSourceEntry ginibreRingOrdinaryWeight F D B a i e -
      crossoverPinnedSourceEntry ginibreRingOrdinaryWeight F D B 0 i e =
      (if e < i then -(a i) • (1:N) else 0) +
        ∑ j : I, ginibreRingOrdinaryWeight i j •
          (if e < j then a i • ((S⁻¹*F j) ⊗ₖ (1:M)) else 0) := by
  intro S
  have hFirst :
      (if e < i then (1:M) ⊗ₖ (D-a i • (1:M)) else 0) -
        (if e < i then (1:M) ⊗ₖ D else 0) =
          if e < i then -(a i) • (1:N) else 0 := by
    by_cases h : e < i
    · simp only [h, ↓reduceIte]
      ext ⟨r,s⟩ ⟨v,w⟩
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.kronecker_apply,
        Matrix.one_apply, Prod.mk.injEq, neg_mul]
      by_cases hr : r=v <;> by_cases hs : s=w <;> simp [hr, hs]
    · simp [h]
  have hTerm (j : I) :
      (if e < j then ((B-a i • (1:M))*S⁻¹*F j) ⊗ₖ (1:M) else 0) -
        (if e < j then (B*S⁻¹*F j) ⊗ₖ (1:M) else 0) =
          -(if e < j then a i • ((S⁻¹*F j) ⊗ₖ (1:M)) else 0) := by
    by_cases h : e < j
    · simp only [h, ↓reduceIte, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
      ext ⟨r,s⟩ ⟨v,w⟩
      simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.kronecker_apply]
      ring
    · simp [h]
  simp only [crossoverPinnedSourceEntry, Pi.zero_apply, zero_smul, sub_zero]
  change (_ - ∑ j : I, ginibreRingOrdinaryWeight i j •
    (if e < j then ((B-a i • (1:M))*S⁻¹*F j) ⊗ₖ (1:M) else 0)) -
    (_ - ∑ j : I, ginibreRingOrdinaryWeight i j •
    (if e < j then (B*S⁻¹*F j) ⊗ₖ (1:M) else 0)) = _
  rw [sub_sub_sub_comm, hFirst, ← Finset.sum_sub_distrib]
  simp only [← smul_sub, hTerm, smul_neg, Finset.sum_neg_distrib, sub_neg_eq_add]

theorem norm_crossoverPinnedSourceEntry_spatial_difference_le [NeZero k]
    (F : I→M) (D B : M) (a : I→ℂ) (i e : I) {U K : ℝ} (hU : 0 ≤ U)
    (hF : ∀ j, ‖F j‖ ≤ U)
    (hS : ‖(∑ j, ginibreRingOrdinaryWeight i j • F j : M)⁻¹‖ ≤ U)
    (hA : ‖a i‖ ≤ K) :
    ‖crossoverPinnedSourceEntry ginibreRingOrdinaryWeight F D B a i e -
      crossoverPinnedSourceEntry ginibreRingOrdinaryWeight F D B 0 i e‖ ≤ K*(1+U^2) := by
  let S := (∑ j, ginibreRingOrdinaryWeight i j • F j : M)
  have hK : 0 ≤ K := (norm_nonneg _).trans hA
  rw [crossoverPinnedSourceEntry_spatial_difference]
  refine (norm_add_le _ _).trans ?_
  have hFirst : ‖(if e < i then -(a i) • (1:N) else 0)‖ ≤ K := by
    split_ifs
    · simpa only [norm_smul, norm_neg, norm_one, mul_one] using hA
    · simpa only [norm_zero] using hK
  have hTerm (j : I) :
      ‖(if e < j then a i • ((S⁻¹*F j) ⊗ₖ (1:M)) else 0)‖ ≤ K*U^2 := by
    split_ifs
    · rw [norm_smul, pow_two]
      apply mul_le_mul hA _ (norm_nonneg _) hK
      exact (l2_norm_ginibreKronecker_one_le _).trans
        ((norm_mul_le _ _).trans (mul_le_mul hS (hF j) (norm_nonneg _) hU))
    · rw [norm_zero]
      positivity
  have hSum : ‖∑ j : I, ginibreRingOrdinaryWeight i j •
      (if e < j then a i • ((S⁻¹*F j) ⊗ₖ (1:M)) else 0)‖ ≤ K*U^2 := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ j : I, ‖ginibreRingOrdinaryWeight i j‖*(K*U^2) := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hTerm j) (norm_nonneg _)
      _ ≤ 1*(K*U^2) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (sum_norm_ginibreRingOrdinaryWeight_le _) (by positivity)
      _ = K*U^2 := one_mul _
  exact (add_le_add hFirst hSum).trans_eq (by ring)

theorem norm_crossoverArcCompactResidual_entry_le [NeZero k]
    (F : I→M) (D B : M) (a : I→ℂ) (L R : I→N) (i e : I) (p q : J)
    {U K : ℝ} (hU : 0 ≤ U) (hF : ∀ j, ‖F j‖ ≤ U)
    (hS : ‖(∑ j, ginibreRingOrdinaryWeight i j • F j : M)⁻¹‖ ≤ U)
    (hA : ‖a i‖ ≤ K) (hL : ‖L i‖ ≤ U) (hR : ‖R e‖ ≤ U) :
    ‖(L i*crossoverPinnedSourceEntry ginibreRingOrdinaryWeight F D B a i e*R e) p q-
      (L i*crossoverPinnedSourceEntry ginibreRingOrdinaryWeight F D B 0 i e*R e) p q‖ ≤
      U^2*K*(1+U^2) := by
  let E := crossoverPinnedSourceEntry ginibreRingOrdinaryWeight F D B a i e -
    crossoverPinnedSourceEntry ginibreRingOrdinaryWeight F D B 0 i e
  have hEq : (L i*crossoverPinnedSourceEntry ginibreRingOrdinaryWeight F D B a i e*R e) p q -
      (L i*crossoverPinnedSourceEntry ginibreRingOrdinaryWeight F D B 0 i e*R e) p q =
        (L i*E*R e) p q := by
    dsimp only [E]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply]
  have hE : ‖E‖ ≤ K*(1+U^2) :=
    norm_crossoverPinnedSourceEntry_spatial_difference_le F D B a i e hU hF hS hA
  rw [hEq]
  calc
    _ ≤ ‖L i*E*R e‖ := norm_entry_le_ginibreL2OperatorNorm _ p q
    _ ≤ (‖L i‖*‖E‖)*‖R e‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (U*(K*(1+U^2)))*U :=
      mul_le_mul (mul_le_mul hL hE (norm_nonneg _) hU) hR (norm_nonneg _) (by
        exact mul_nonneg hU ((norm_nonneg E).trans hE))
    _ = _ := by ring

theorem norm_crossoverArcWeightedLiftedSource_sub_le_on_compact [NeZero k]
    (F : I→M) (D B : M) (a : I→ℂ) (L R : I→N)
    (G : Matrix (I×J) (I×J) ℂ) (u v : ℂ) {W U K H M₀ E : ℝ} (hW : 0<W)
    (hU : 0 ≤ U) (hF : ∀ j, ‖F j‖ ≤ U)
    (hS : ∀ i, IsUnit (∑ j, ginibreRingOrdinaryWeight i j • F j : M).det)
    (hSi : ∀ i, ‖(∑ j, ginibreRingOrdinaryWeight i j • F j : M)⁻¹‖ ≤ U)
    (hA : ∀ i, ‖a i‖ ≤ K) (hL : ∀ i, ‖L i‖ ≤ U) (hR : ∀ e, ‖R e‖ ≤ U)
    (hu : u.re ≤ M₀) (hv : v.re ≤ M₀) (hE : E ≤ 1) (hδ : ‖v-u‖ ≤ E) :
    let ε := (Real.sqrt (((l+1:ℕ):ℝ)*W))⁻¹
    let M₁ := G+crossoverArcLiftedSourceResidual F D B a L R ε
    let M₀' := G+crossoverArcLiftedSourceResidual F D B 0 L R ε
    ginibreComplexFrobeniusSq M₁≤H → ginibreComplexFrobeniusSq M₀'≤H →
    ‖Complex.exp v*crossoverFiniteDet₂ M₁-Complex.exp u*crossoverFiniteDet₂ M₀'‖≤
      Real.exp M₀*(Real.exp (4*H+1)*Real.sqrt (4*(k:ℝ)^4*(U^2*K*(1+U^2))^2/W) +
        2*Real.exp (H/2)*E) :=
  norm_crossoverArcWeightedLiftedSource_sub_le F D B a L R G u v hW hS
    (fun i e p q ↦ norm_crossoverArcCompactResidual_entry_le F D B a L R i e p q
      hU hF (hSi i) (hA i) (hL i) (hR e)) hu hv hE hδ

end NHBandPoisson
