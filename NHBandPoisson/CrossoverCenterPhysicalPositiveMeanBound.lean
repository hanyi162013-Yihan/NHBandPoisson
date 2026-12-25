module

public import NHBandPoisson.CrossoverCenterPhysicalPositiveMean
public import NHBandPoisson.GinibreRingInverseSummability

/-! The skew mean correction is bounded by the Hilbert--Schmidt
energy of the arithmetic mean of the mass increments. -/

@[expose] public noncomputable section

open Matrix
open scoped Fin.CommRing

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "X[" k "]" => HermitianMatrixCoordinates (k+1)
local notation "M[" k "]" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ

set_option maxHeartbeats 10500000 in
theorem exists_sum_norm_crossoverCenterPositiveSkewTraceLogLag_le :
    ∃ D : ℝ, 0<D ∧ ∀ l : ℕ, 3≤l+1 →
      ‖∑ h : J[l],crossoverCenterPositiveSkewTraceLogLag h‖≤D := by
  obtain ⟨C,r,hC,hr,hr₁,H⟩ := exists_crossoverRankOneFlatInverse_entry_geometric (by norm_num : (0:ℝ)<1)
  let D := C^2*(2*(1-r)⁻¹)
  refine ⟨C/36+D/162,by unfold D; positivity,?_⟩
  intro l hl
  let f (i : J[l]) := (ginibreFlatAugmentedSiteEdge (l+1) 0)⁻¹ (.inr i) (.inr 0)
  have hf (i : J[l]) : ‖f i‖≤C*r^(cyclicBlockDistance i 0) :=
    H l hl 0 (by simp) false false i 0
  have h₀ (i : J[l]) : ‖f i‖≤C :=
    (hf i).trans (mul_le_of_le_one_right hC.le (pow_le_one₀ hr.le hr₁.le))
  have hPair (a : J[l]) (g : J[l]→J[l]) :
      (∑ h : J[l], ‖f (h+a)*f (g h)‖)≤D := by
    calc
      _ ≤ ∑ h : J[l], C^2*r^(cyclicBlockDistance (h+a) 0) := by
        apply Finset.sum_le_sum
        intro h _
        rw [norm_mul]
        exact (mul_le_mul (hf _) (h₀ _) (norm_nonneg _) (by positivity)).trans_eq (by ring)
      _ = C^2*(∑ h : J[l], r^(cyclicBlockDistance h 0)) := by
        rw [← Finset.mul_sum]
        exact congrArg (fun b : ℝ ↦ C^2*b)
          (Equiv.sum_comp (Equiv.addRight a) (fun h : J[l] ↦ r^(cyclicBlockDistance h 0)))
      _ ≤ D := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg C)
        simp_rw [cyclicBlockDistance_comm _ (0:J[l])]
        exact sum_pow_cyclicBlockDistance_le 0 hr.le hr₁
  have hSkew : (∑ h : J[l], ‖crossoverCenterPositiveSkewLag h‖)≤D/81 := by
    have hA := hPair 1 (fun h ↦ 1-h)
    have hB := hPair 0 (fun h ↦ -h)
    have hC' := hPair (-1) (fun h ↦ -h-1)
    simp only [add_zero,← sub_eq_add_neg] at hB hC'
    calc
      _ ≤ ∑ h : J[l], (‖f (h+1)*f (1-h)‖+2*‖f h*f (-h)‖+‖f (h-1)*f (-h-1)‖)/324 := by
        apply Finset.sum_le_sum
        intro h _
        change ‖(f (h+1)*f (1-h)-2*f h*f (-h)+f (h-1)*f (-h-1))/324‖≤_
        rw [norm_div,Complex.norm_ofNat]
        apply div_le_div_of_nonneg_right _ (by norm_num)
        refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) le_rfl)
        rw [show (2:ℂ)*f h*f (-h)=2*(f h*f (-h)) by ring,norm_mul (2:ℂ),Complex.norm_ofNat]
      _ ≤ _ := by
        simp only [← Finset.sum_div,Finset.sum_add_distrib,← Finset.mul_sum]
        linarith
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ h : J[l], (‖if h=0 then f 1/36 else 0‖+‖crossoverCenterPositiveSkewLag h/2‖) :=
      Finset.sum_le_sum fun h _ ↦ norm_sub_le _ _
    _ ≤ _ := by
      simp only [apply_ite (norm : ℂ→ℝ),norm_zero,Finset.sum_add_distrib,Finset.sum_ite_eq',
        Finset.mem_univ,ite_true,norm_div,Complex.norm_ofNat,← Finset.sum_div]
      linarith [h₀ 1]

theorem ginibreHilbertSchmidtSq_crossoverCenterMassSkewLinear_le {k : ℕ} (Y : M[k]) :
    ginibreHilbertSchmidtSq (crossoverCenterMassSkewLinear k Y)≤ginibreHilbertSchmidtSq Y := by
  simp only [ginibreHilbertSchmidtSq_eq_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  change ‖if j < i then Y i j else if i < j then -Y i j else 0‖^2≤_
  split_ifs <;> simp

set_option maxHeartbeats 8500000 in
theorem exists_norm_crossoverCenterPhysicalPositiveCoefficient_sub_mass_le (k : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ l : ℕ, 3≤l+1 → ∀ x : J[l]→X[k],
      let Y := hermitianMatrixOfCoordinates ∘ x
      ‖crossoverCenterPhysicalPositiveCoefficient x-crossoverCenterHermitianPositiveLagCoefficient Y‖≤
        C*(((l+1:ℕ):ℝ)*ginibreHilbertSchmidtSq (crossoverCenterPositiveMassMean Y)) := by
  obtain ⟨D,hD,H⟩ := exists_sum_norm_crossoverCenterPositiveSkewTraceLogLag_le
  refine ⟨((k+1:ℕ):ℝ)*D,by positivity,?_⟩
  intro l hl x Y
  let u := crossoverCenterMassSkewLinear k (crossoverCenterPositiveMassMean Y)
  rw [crossoverCenterPhysicalPositiveCoefficient_eq_mass_add_skewMean hl x]
  change ‖crossoverCenterHermitianPositiveLagCoefficient Y+
    ((k+1:ℕ):ℂ)*((l+1:ℕ):ℂ)*(∑ h : J[l],crossoverCenterPositiveSkewTraceLogLag h)*(u^2).trace-
      crossoverCenterHermitianPositiveLagCoefficient Y‖≤_
  rw [add_sub_cancel_left]
  have hT : ‖(u^2).trace‖≤ginibreHilbertSchmidtSq u := by
    have he : ginibreComplexFrobeniusSq u=ginibreHilbertSchmidtSq u := by
      rw [ginibreComplexFrobeniusSq,ginibreHilbertSchmidtSq_eq_sum,Finset.sum_comm]
    rw [← he,pow_two]
    exact (sq_le_sq₀ (norm_nonneg _) (ginibreComplexFrobeniusSq_nonneg u)).mp
      (by simpa only [pow_two] using sq_norm_trace_mul_le_ginibreComplexFrobeniusSq u u)
  have hU := ginibreHilbertSchmidtSq_crossoverCenterMassSkewLinear_le (crossoverCenterPositiveMassMean Y)
  simp only [norm_mul,Complex.norm_natCast]
  calc
    _ ≤ ((k+1:ℕ):ℝ)*((l+1:ℕ):ℝ)*D*ginibreHilbertSchmidtSq (crossoverCenterPositiveMassMean Y) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left (H l hl) (by positivity)) (hT.trans hU)
        (norm_nonneg _) (by positivity)
    _ = _ := by ring

end NHBandPoisson
