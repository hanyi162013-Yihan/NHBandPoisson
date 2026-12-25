module

public import NHBandPoisson.CrossoverPhysicalLocalRowEnvelope
public import NHBandPoisson.CrossoverDefectAugmentedRows
public import NHBandPoisson.CrossoverShearRegressionCoefficient
public import NHBandPoisson.GinibreLocalSpecialLinear

/-! Large positive increments have polynomial local coefficient costs.
The conditional covariance inverse has a uniform floor from the middle site. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator BigOperators

namespace NHBandPoisson

variable {F : Type*} [Fintype F] [DecidableEq F] [Nonempty F]
local notation "M" => Matrix F F ℂ

omit [Nonempty F] in
theorem ginibreLocalSpecialWeight_floor (g h : M) :
    (ginibreLocalSpecialWeight g h).PosDef ∧
      ((1/3:ℝ):ℂ) • (1:M) ≤ ginibreLocalSpecialWeight g h := by
  have hg := Matrix.posSemidef_self_mul_conjTranspose g
  have hh := Matrix.posSemidef_self_mul_conjTranspose h
  have hpos : (g*gᴴ + 1+h*hᴴ).PosDef := (Matrix.PosDef.posSemidef_add hg Matrix.PosDef.one).add_posSemidef hh
  have he : ginibreLocalSpecialWeight g h = (1/3:ℝ) • (g*gᴴ+1+h*hᴴ) := by
    unfold ginibreLocalSpecialWeight ginibreTripleWeight
    change (1/3:ℂ) • (g*gᴴ+1+h*hᴴ) = ((1/3:ℝ):ℂ) • _
    push_cast
    rfl
  rw [he]
  constructor
  · exact hpos.smul (by norm_num : (0:ℝ)<1/3)
  · have hs := (hg.add hh).smul (by norm_num : (0:ℝ)≤1/3)
    have heq : (1/3:ℝ) • (g*gᴴ+1+h*hᴴ)-((1/3:ℝ):ℂ) • (1:M) =
        (1/3:ℝ) • (g*gᴴ+h*hᴴ) := by
      change (1/3:ℝ) • (g*gᴴ+1+h*hᴴ)-(1/3:ℝ) • (1:M) = _
      rw [← smul_sub]
      congr 1
      abel
    exact Matrix.le_iff.mpr (heq.symm ▸ hs)

theorem norm_ginibreLocalSpecialWeight_inv_le (g h : M) :
    ‖(ginibreLocalSpecialWeight g h)⁻¹‖ ≤ 3 := by
  obtain ⟨hpos,hfloor⟩ := ginibreLocalSpecialWeight_floor g h
  simpa using norm_crossoverTerminalCovariance_inv_le _ hpos (by norm_num : (0:ℝ)<1/3) hfloor

theorem norm_ginibreLocalSpecialThetaLeft_le (g h : M) :
    ‖ginibreLocalSpecialThetaLeft g h‖ ≤ ‖g‖ := by
  unfold ginibreLocalSpecialThetaLeft
  rw [norm_smul]
  calc
    _ ≤ ‖(1/3:ℂ)‖*(3*‖g‖) := mul_le_mul_of_nonneg_left
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        (norm_ginibreLocalSpecialWeight_inv_le g h) (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by norm_num [norm_div]; ring

theorem norm_ginibreLocalSpecialThetaRight_le (g h : M) :
    ‖ginibreLocalSpecialThetaRight g h‖ ≤ ‖h‖^2 := by
  unfold ginibreLocalSpecialThetaRight
  rw [norm_smul]
  have hh : ‖h*hᴴ‖ ≤ ‖h‖^2 := by
    simpa only [Matrix.l2_opNorm_conjTranspose, ← pow_two] using norm_mul_le h hᴴ
  calc
    _ ≤ ‖(-1/3:ℂ)‖*(3*‖h‖^2) := mul_le_mul_of_nonneg_left
      ((norm_mul_le _ _).trans (mul_le_mul (norm_ginibreLocalSpecialWeight_inv_le g h)
        hh (norm_nonneg _) (by norm_num))) (norm_nonneg _)
    _ = _ := by norm_num [norm_div]; ring

theorem norm_ginibreLocalSpecialEdgeCovariance_entry_le (g h : M) (i j : F ⊕ F) :
    ‖ginibreLocalSpecialEdgeCovariance g h i j‖ ≤ (1+‖g‖+‖h‖)^4 := by
  let b := 1+‖g‖+‖h‖
  let G := h*hᴴ
  let S := (ginibreLocalSpecialWeight g h)⁻¹
  have hb : 1 ≤ b := by unfold b; linarith only [norm_nonneg g,norm_nonneg h]
  have hb₀ : 0 ≤ b := zero_le_one.trans hb
  have hg : ‖g‖ ≤ b := by unfold b; linarith only [norm_nonneg h]
  have hh : ‖h‖ ≤ b := by unfold b; linarith only [norm_nonneg g]
  have hG : ‖G‖ ≤ b^2 := by
    refine (norm_mul_le _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose,← pow_two]
    exact pow_le_pow_left₀ (norm_nonneg _) hh 2
  have hg' : ‖g‖ ≤ b^2 := hg.trans (le_self_pow₀ hb (by norm_num))
  have hpair (A B : M) (hA : ‖A‖ ≤ b^2) (hB : ‖B‖ ≤ b^2) :
      ‖(1/9:ℂ) • (Aᴴ*S*B)‖ ≤ b^4/3 := by
    have hS := norm_ginibreLocalSpecialWeight_inv_le g h
    have hmul : ‖Aᴴ*S*B‖ ≤ (b^2*3)*b^2 := by
      refine (norm_mul_le _ _).trans (mul_le_mul ?_ hB (norm_nonneg _) (by positivity))
      refine (norm_mul_le _ _).trans ?_
      rw [Matrix.l2_opNorm_conjTranspose]
      exact mul_le_mul hA hS (norm_nonneg _) (by positivity)
    rw [norm_smul]
    refine (mul_le_mul_of_nonneg_left hmul (norm_nonneg _)).trans_eq ?_
    norm_num [norm_div]
    ring
  have hdiag (A B : M) (hA : ‖A‖ ≤ b^2) (hB : ‖B‖ ≤ b^2) :
      ‖(1/3:ℂ) • A-(1/9:ℂ) • (Bᴴ*S*B)‖ ≤ b^4 := by
    have hp : b^2 ≤ b^4 := calc
      _ = (b^2)^1 := by rw [pow_one]
      _ ≤ (b^2)^2 := pow_le_pow_right₀ (one_le_pow₀ hb) (by norm_num)
      _ = _ := by ring
    have hterm : ‖(1/3:ℂ) • A‖ ≤ b^2/3 := by
      rw [norm_smul]
      norm_num [norm_div]
      linarith only [hA]
    exact (norm_sub_le _ _).trans ((add_le_add hterm (hpair B B hB hB)).trans
      (by linarith only [hp,pow_nonneg hb₀ 4]))
  have hOne : ‖(1:M)‖ ≤ b^2 := by simpa only [norm_one] using (one_le_pow₀ hb : 1 ≤ b^2)
  have hThird : b^4/3 ≤ b^4 := by linarith only [pow_nonneg hb₀ 4]
  change _ ≤ b^4
  rw [ginibreLocalSpecialEdgeCovariance_eq_blocks]
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂]
  · exact (norm_entry_le_ginibreL2OperatorNorm _ _ _).trans (hdiag 1 g hOne hg')
  · exact (norm_entry_le_ginibreL2OperatorNorm _ _ _).trans ((hpair g G hg' hG).trans hThird)
  · exact (norm_entry_le_ginibreL2OperatorNorm _ _ _).trans ((hpair G g hG hg').trans hThird)
  · exact (norm_entry_le_ginibreL2OperatorNorm _ _ _).trans (hdiag G G hG hG)

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "P[" k "]" => F[k] × F[k]
local notation "I[" k "," l "]" => (J[l] × P[k]) ⊕ (J[l] × P[k])

theorem norm_ginibreRingGaugedAugmented_entry_le_local_frame {l k : ℕ}
    (g h R : J[l] → M[k]) (Y : J[l] → ComplexUnitary (F[k]))
    {s : ℂ} (hs : ‖s‖ ≤ 1) (i j : I[k,l]) :
    let p := ginibreRingAugmentedSite i
    let q := finRotate (l+1) p
    let B (v : J[l]) := (1+‖g v‖+‖h v‖)^4
    ‖ginibreRingGaugedAugmented g h R Y s i j‖ ≤ 4*(B p*B q)*(1+‖R p‖) := by
  intro p q B
  classical
  let g₀ (v : J[l]) := if v = p ∨ v = q then g v else 0
  let h₀ (v : J[l]) := if v = p ∨ v = q then h v else 0
  have hB (v : J[l]) : 1 ≤ B v := one_le_pow₀ (by linarith only [norm_nonneg (g v),norm_nonneg (h v)])
  have hprod : 1 ≤ B p*B q := one_le_mul_of_one_le_of_one_le (hB p) (hB q)
  have hLoc (v : J[l]) : (1+‖g₀ v‖+‖h₀ v‖)^4 ≤ B p*B q := by
    by_cases hv : v = p ∨ v = q
    · simp only [g₀,h₀,ite_eq_left hv]
      change B v ≤ B p*B q
      rcases hv with rfl | rfl
      · exact le_mul_of_one_le_right (by positivity) (hB q)
      · exact le_mul_of_one_le_left (by positivity) (hB p)
    · simpa only [g₀,h₀,ite_eq_right hv,norm_zero,add_zero,one_pow] using hprod
  have hbase (v : J[l]) : 1 ≤ 1+‖g₀ v‖+‖h₀ v‖ := by linarith only [norm_nonneg (g₀ v),norm_nonneg (h₀ v)]
  have hg (v : J[l]) : ‖g₀ v‖ ≤ (1+‖g₀ v‖+‖h₀ v‖)^4 :=
    (by linarith only [norm_nonneg (h₀ v)] :
      ‖g₀ v‖ ≤ 1+‖g₀ v‖+‖h₀ v‖).trans (le_self_pow₀ (hbase v) (by norm_num))
  have hh (v : J[l]) : ‖h₀ v‖^2 ≤ (1+‖g₀ v‖+‖h₀ v‖)^4 := by
    have h : ‖h₀ v‖ ≤ 1+‖g₀ v‖+‖h₀ v‖ := by linarith only [norm_nonneg (g₀ v)]
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
      (pow_le_pow_right₀ (hbase v) (by norm_num))
  have hEq := ginibreRingGaugedAugmented_row_eq_of_local g h R g₀ h₀ R Y Y s i
    (by change g p = g₀ p; simp [g₀])
    (by change h p = h₀ p; simp [h₀])
    (by change g q = g₀ q; simp [g₀])
    (by change h q = h₀ q; simp [h₀]) rfl rfl j
  rw [hEq]
  exact norm_ginibreRingGaugedAugmented_entry_le_of_coefficient_bounds g₀ h₀ R Y s hs hprod
    (fun v a b => (norm_entry_le_ginibreL2OperatorNorm _ a b).trans
      ((norm_ginibreLocalSpecialThetaLeft_le _ _).trans ((hg v).trans (hLoc v))))
    (fun v a b => (norm_entry_le_ginibreL2OperatorNorm _ a b).trans
      ((norm_ginibreLocalSpecialThetaRight_le _ _).trans ((hh v).trans (hLoc v))))
    (fun v a b => (norm_ginibreLocalSpecialEdgeCovariance_entry_le _ _ a b).trans (hLoc v)) i j

end NHBandPoisson
