module

public import NHBandPoisson.CrossoverCenterPositiveLagBridgeLimit
public import NHBandPoisson.CrossoverSourcePositiveCouplingEnergy
public import NHBandPoisson.GinibreComplexFrobenius

/-! The arithmetic mean of the multiplicatively closed positive
increments has Hilbert--Schmidt energy of order one over the width. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "X[" k "]" => HermitianMatrixCoordinates (k+1)
local notation "M[" k "]" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "P[" k "]" => (Fin (k+1)×Fin (k+1))
local notation "Pair[" l "," k "]" => (Fin l→X[k])×(J[l]→X[k])

theorem continuous_crossoverCenterPositiveMassMean {k l : ℕ} :
    Continuous (crossoverCenterPositiveMassMean (k:=k) (l:=l)) := by
  unfold crossoverCenterPositiveMassMean
  have h : Continuous (fun X : J[l]→M[k] ↦ ∑ i : J[l],X i) :=
    continuous_finsetSum _ fun i _ ↦ continuous_apply i
  exact h.const_smul (((l+1:ℕ):ℂ)⁻¹)

theorem crossoverCenterPositiveMassMean_sub {k l : ℕ} (X Y : J[l]→M[k]) :
    crossoverCenterPositiveMassMean (fun i ↦ X i-Y i)=
      crossoverCenterPositiveMassMean X-crossoverCenterPositiveMassMean Y := by
  simp only [crossoverCenterPositiveMassMean,Finset.sum_sub_distrib,smul_sub]

theorem crossoverCenterPositiveMassMean_real_smul {k l : ℕ} (s : ℝ) (X : J[l]→M[k]) :
    crossoverCenterPositiveMassMean (fun i ↦ s • X i)=s • crossoverCenterPositiveMassMean X := by
  simp only [crossoverCenterPositiveMassMean,← Finset.smul_sum,← Complex.coe_smul,smul_smul,mul_comm]

private theorem length_mul_norm_sq_crossoverCenterPositiveMassMean_le {k l : ℕ} (Z : J[l]→M[k]) :
    ((l+1:ℕ):ℝ)*‖crossoverCenterPositiveMassMean Z‖^2≤∑ i, ‖Z i‖^2 := by
  let L : ℝ := ((l+1:ℕ):ℝ)
  have hL : 0<L := by unfold L; positivity
  have hSq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset J[l])
    (fun _ ↦ (1:ℝ)) (fun i ↦ ‖Z i‖)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hSq
  have hN : ‖∑ i : J[l], Z i‖^2≤L*(∑ i, ‖Z i‖^2) :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans hSq
  have hNorm : ‖crossoverCenterPositiveMassMean Z‖=L⁻¹*‖∑ i : J[l], Z i‖ := by
    rw [crossoverCenterPositiveMassMean,norm_smul,norm_inv,Complex.norm_natCast]
  rw [hNorm]
  calc
    _ = L⁻¹*‖∑ i : J[l],Z i‖^2 := by change L*(L⁻¹*_)^2=_; field_simp
    _ ≤ L⁻¹*(L*(∑ i, ‖Z i‖^2)) := mul_le_mul_of_nonneg_left hN (inv_nonneg.mpr hL.le)
    _ = _ := by rw [← mul_assoc,inv_mul_cancel₀ hL.ne',one_mul]

private theorem ginibreHilbertSchmidtSq_add_le_two {k : ℕ} (A B : M[k]) :
    ginibreHilbertSchmidtSq (A+B)≤2*(ginibreHilbertSchmidtSq A+ginibreHilbertSchmidtSq B) := by
  have h (T : M[k]) : ginibreComplexFrobeniusSq T=ginibreHilbertSchmidtSq T := by
    rw [ginibreComplexFrobeniusSq,ginibreHilbertSchmidtSq_eq_sum,Finset.sum_comm]
  simpa only [h] using ginibreComplexFrobeniusSq_add_le A B

private theorem ginibreHilbertSchmidtSq_le_rank_l2OpNorm {k : ℕ} (A : M[k]) :
    ginibreHilbertSchmidtSq A≤((k+1:ℕ):ℝ)*‖A‖^2 := by
  have h (T : M[k]) : ginibreComplexFrobeniusSq T=ginibreHilbertSchmidtSq T := by
    rw [ginibreComplexFrobeniusSq,ginibreHilbertSchmidtSq_eq_sum,Finset.sum_comm]
  have h₀ : ginibreComplexFrobeniusSq (1:M[k])=((k+1:ℕ):ℝ) := by
    rw [h,ginibreHilbertSchmidtSq,Matrix.conjTranspose_one,one_mul,Matrix.trace_one,Fintype.card_fin]
    simp
  have hM := ginibreComplexFrobeniusSq_mul_le A (1:M[k])
  rw [mul_one,h A,h₀,mul_comm] at hM
  exact hM

set_option maxHeartbeats 15500000 in
theorem exists_integral_crossoverCenterClosedFrameMeanEnergy_le (k : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ l : ℕ, 1≤l → ∀ {W : ℝ}, 0<W →
      let ρ := crossoverHierarchicalFrameCoupling l 0 W (k+1)
      let Y (z : Pair[l,k]) (i : J[l]) := hermitianMatrixOfCoordinates (ginibreFrameCloseCoordinates z.1 i)
      let E (z : Pair[l,k]) := ((l+1:ℕ):ℝ)*ginibreHilbertSchmidtSq (crossoverCenterPositiveMassMean (Y z))
      Integrable E ρ ∧ (∫ z,E z ∂ρ)≤C/W := by
  obtain ⟨B,hB,D,hD,H⟩ := exists_crossoverSourcePositiveCoupling_energy (k+1) (δ:=1) zero_lt_one le_rfl
  let d : ℝ := ((k+1:ℕ):ℝ)
  refine ⟨2*(d*B+d^2*12^2),by positivity,?_⟩
  intro l hl W hW ρ Y E
  let L : ℝ := ((l+1:ℕ):ℝ)
  let s := Real.sqrt W
  let Z (z : Pair[l,k]) (i : J[l]) := hermitianMatrixOfCoordinates (s • ginibreFrameCloseCoordinates z.1 i)
  let A (z : Pair[l,k]) (i : J[l]) := hermitianMatrixOfCoordinates (s • z.2 i)
  let R (z : Pair[l,k]) := ∑ i, ‖Z z i-A z i‖^2
  let V (z : Pair[l,k]) := L*ginibreHilbertSchmidtSq (crossoverCenterPositiveMassMean (A z))
  let S (z : Pair[l,k]) := L*ginibreHilbertSchmidtSq (crossoverCenterPositiveMassMean (Z z))
  have hR : Integrable R ρ ∧ (∫ z,R z ∂ρ)≤B := (H hl le_rfl (by norm_num) hW).1
  have hF : ∀ i, Measurable (fun z ↦ Z z i) := fun i ↦
    (continuous_hermitianMatrixOfCoordinates _).measurable.comp
      ((((measurable_pi_apply i).comp measurable_ginibreFrameCloseCoordinates).comp measurable_fst).const_smul s)
  have hS : Measurable S :=
    (measurable_ginibreHilbertSchmidtSq.comp
      (continuous_crossoverCenterPositiveMassMean.measurable.comp (measurable_pi_iff.mpr hF))).const_mul L
  have hAm : Measurable A := measurable_pi_iff.mpr fun i ↦
    (continuous_hermitianMatrixOfCoordinates _).measurable.comp
      (((measurable_pi_apply i).comp measurable_snd).const_smul s)
  let w := crossoverScalarARWeight 0 (l+1)
  let γ := Measure.pi (fun _ : J[l]×P[k] ↦ gaussianReal 0 1)
  let T := crossoverSourceFilteredHermitian (k:=k+1) (L:=l+1) (Finset.range (l+1)) w
  have hLaw : ρ.map A=γ.map T :=
    map_crossoverSource_standardizedUnrestrictedFrame_eq_FrobeniusFilter (k:=k) (q:=0) (δ:=1)
      le_rfl zero_lt_one le_rfl (by norm_num) hW (by omega)
  have hTm : Measurable T :=
    measurable_pi_iff.mpr fun i ↦ (continuous_crossoverSourceFilteredHermitian _ _ i).measurable
  let f (y : J[l]→M[k]) := L*ginibreHilbertSchmidtSq (crossoverCenterPositiveMassMean y)
  have hf : Measurable f :=
    (measurable_ginibreHilbertSchmidtSq.comp continuous_crossoverCenterPositiveMassMean.measurable).const_mul L
  have hFilter : (∑ j ∈ Finset.range (l+1), |w j|)≤12 := by
    simpa only [w,Nat.Ico_zero_eq_range,pow_zero,mul_one,one_pow,div_one] using
      sum_abs_crossoverScalarARWeight_tail_le (q:=0) (δ:=1) le_rfl zero_lt_one le_rfl
        (by norm_num) (Nat.succ_pos l) (Nat.zero_le (l+1))
  obtain ⟨hT,hT'⟩ := integrable_and_integral_crossoverCenterPositiveGaussianMean k l w
  have hV : Integrable V ρ := by
    change Integrable (f ∘ A) ρ
    rw [← integrable_map_measure hf.aestronglyMeasurable hAm.aemeasurable,hLaw,
      integrable_map_measure hf.aestronglyMeasurable hTm.aemeasurable]
    exact hT
  have hV' : (∫ z,V z ∂ρ)≤d^2*12^2 := by
    change (∫ z,f (A z) ∂ρ)≤_
    rw [← integral_map hAm.aemeasurable hf.aestronglyMeasurable,hLaw,
      integral_map hTm.aemeasurable hf.aestronglyMeasurable]
    change (∫ z,f (T z) ∂γ)≤_
    rw [show (∫ z,f (T z) ∂γ)=_ from hT',← sq_abs (∑ j ∈ Finset.range (l+1),w j)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
      ((Finset.abs_sum_le_sum_abs _ _).trans hFilter) 2) (sq_nonneg d)
  have hPoint (z : Pair[l,k]) : S z≤2*(d*R z+V z) := by
    let p := crossoverCenterPositiveMassMean (Z z)
    let q := crossoverCenterPositiveMassMean (A z)
    have hQ : L*ginibreHilbertSchmidtSq (p-q)≤d*R z := by
      rw [← crossoverCenterPositiveMassMean_sub]
      calc
        _ ≤ L*(d*‖crossoverCenterPositiveMassMean (fun i ↦ Z z i-A z i)‖^2) :=
          mul_le_mul_of_nonneg_left (ginibreHilbertSchmidtSq_le_rank_l2OpNorm _) (by positivity)
        _ ≤ _ := by
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left (length_mul_norm_sq_crossoverCenterPositiveMassMean_le _) (by positivity)
    change L*ginibreHilbertSchmidtSq p≤_
    rw [show p=p-q+q by abel]
    refine (mul_le_mul_of_nonneg_left (ginibreHilbertSchmidtSq_add_le_two _ _) (by positivity : 0≤L)).trans ?_
    change L*(2*(ginibreHilbertSchmidtSq (p-q)+ginibreHilbertSchmidtSq q))≤2*(d*R z+V z)
    change L*(2*(ginibreHilbertSchmidtSq (p-q)+ginibreHilbertSchmidtSq q))≤2*(d*R z+L*ginibreHilbertSchmidtSq q)
    linarith only [hQ]
  have hU : Integrable (fun z ↦ 2*(d*R z+V z)) ρ := ((hR.1.const_mul d).add hV).const_mul _
  have hSI : Integrable S ρ := hU.mono' hS.aestronglyMeasurable (.of_forall fun z ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (by unfold L; positivity)
      (ginibreHilbertSchmidtSq_nonneg' (crossoverCenterPositiveMassMean (Z z))))]
    exact hPoint z)
  have hS' : (∫ z,S z ∂ρ)≤2*(d*B+d^2*12^2) := by
    apply (integral_mono hSI hU hPoint).trans
    rw [integral_const_mul,integral_add (hR.1.const_mul d) hV,integral_const_mul]
    gcongr
    exact hR.2
  have hZ (z : Pair[l,k]) : Z z=(fun i ↦ s • Y z i) := by
    funext i
    exact (hermitianMatrixOfCoordinatesLinear (k+1)).map_smul s _
  have hE (z : Pair[l,k]) : E z=W⁻¹*S z := by
    change _=W⁻¹*(L*ginibreHilbertSchmidtSq (crossoverCenterPositiveMassMean (Z z)))
    rw [hZ,crossoverCenterPositiveMassMean_real_smul,← Complex.coe_smul,ginibreHilbertSchmidtSq_smul,
      Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hW.le]
    unfold E L
    field_simp
  rw [show E=_ from funext hE]
  refine ⟨hSI.const_mul _,?_⟩
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hS' (inv_nonneg.mpr hW.le)).trans_eq (by ring)

end NHBandPoisson
