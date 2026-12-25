module

public import NHBandPoisson.CrossoverCenterPhysicalMixedGaussian
public import NHBandPoisson.CrossoverSourcePositiveCouplingEnergy
public import NHBandPoisson.GinibrePositiveFrameLocalExpansion

/-! The physical mixed trace is stable in mean under the coupling
between conditioned and unrestricted positive frames. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped Fin.CommRing Matrix.Norms.L2Operator ComplexOrder

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "X[" k "]" => HermitianMatrixCoordinates (k+1)
local notation "M[" k "]" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "Pair[" l "," k "]" => (Fin l→X[k])×(J[l]→X[k])

def crossoverCenterMixedMassLag {k l : ℕ} (Y : J[l]→M[k]) (y : J[l]→ℝ) : ℂ :=
  ∑ h : J[l],crossoverCenterPhysicalMixedLag h*∑ i : J[l],((Y i).trace.re:ℂ)*(y (i+h):ℂ)

theorem crossoverCenterPhysicalMixedTraceLog_eq_mixedMassLag {k l : ℕ}
    (x : J[l]→X[k]) (Y : J[l]→M[k]) (y : J[l]→ℝ)
    (hy : ∀ i,(Y i).trace=(y i:ℂ)) :
    crossoverCenterPhysicalMixedTraceLog x Y=(-Complex.I)*crossoverCenterMixedMassLag
      (hermitianMatrixOfCoordinates ∘ x) y := by
  rw [crossoverCenterPhysicalMixedTraceLog_eq_lag]
  have hTr (i : J[l]) : (hermitianMatrixOfCoordinates (x i)).trace.re=∑ j,(x i).1 j := by
    simp only [Matrix.trace,Matrix.diag_apply,Complex.re_sum,hermitianMatrixOfCoordinates_diag,Complex.ofReal_re]
  simp only [crossoverCenterMixedMassLag,Function.comp_apply,hTr,Matrix.trace_smul,smul_eq_mul,hy]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem crossoverCenterMixedMassLag_sub {k l : ℕ} (X Y : J[l]→M[k]) (y : J[l]→ℝ) :
    crossoverCenterMixedMassLag X y-crossoverCenterMixedMassLag Y y =
      crossoverCenterMixedMassLag (fun i ↦ X i-Y i) y := by
  simp only [crossoverCenterMixedMassLag,Matrix.trace_sub,Complex.sub_re,Complex.ofReal_sub,
    sub_mul,Finset.sum_sub_distrib,mul_sub]

theorem crossoverCenterMixedMassLag_smul {k l : ℕ} (s : ℝ) (Y : J[l]→M[k]) (y : J[l]→ℝ) :
    crossoverCenterMixedMassLag (fun i ↦ s • Y i) y=(s:ℂ)*crossoverCenterMixedMassLag Y y := by
  simp only [crossoverCenterMixedMassLag,← Complex.coe_smul,Matrix.trace_smul,smul_eq_mul,
    Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero,Complex.ofReal_mul]
  simp_rw [mul_assoc,← Finset.mul_sum,mul_left_comm (crossoverCenterPhysicalMixedLag _) (s:ℂ)]
  rw [← Finset.mul_sum]

theorem continuous_crossoverCenterMixedMassLag {k l : ℕ} :
    Continuous (fun z : (J[l]→M[k])×(J[l]→ℝ) ↦ crossoverCenterMixedMassLag z.1 z.2) := by
  have hTr : Continuous (fun A : M[k] ↦ A.trace) := by
    simp only [Matrix.trace,Matrix.diag_apply]
    exact continuous_finsetSum _ fun i _ ↦ continuous_id.matrix_elem i i
  unfold crossoverCenterMixedMassLag
  refine continuous_finsetSum _ fun h _ ↦ continuous_const.mul (continuous_finsetSum _ fun i _ ↦ ?_)
  exact (Complex.continuous_ofReal.comp (Complex.continuous_re.comp
    (hTr.comp ((continuous_apply i).comp continuous_fst)))).mul
      (Complex.continuous_ofReal.comp ((continuous_apply (i+h)).comp continuous_snd))

set_option maxHeartbeats 10000000 in
theorem norm_crossoverCenterMixedMassLag_le {k l : ℕ} (X : J[l]→M[k]) (y : J[l]→ℝ) :
    ‖crossoverCenterMixedMassLag X y‖ ≤
      (∑ h : J[l],‖crossoverCenterPhysicalMixedLag h‖)*
        ((((k+1:ℕ):ℝ)^2*(∑ i,‖X i‖^2)+(∑ i,(y i)^2))/2) := by
  let d : ℝ := ((k+1:ℕ):ℝ)
  have h (h : J[l]) : ‖∑ i : J[l],((X i).trace.re:ℂ)*(y (i+h):ℂ)‖≤
      (d^2*(∑ i,‖X i‖^2)+(∑ i,(y i)^2))/2 := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    calc
      _ ≤ ∑ i : J[l], (d^2*‖X i‖^2+(y (i+h))^2)/2 := by
        apply Finset.sum_le_sum
        intro i _
        have hTr : |(X i).trace.re|≤d*‖X i‖ := by
          simpa only [d,Nat.cast_add,Nat.cast_one] using norm_trace_le_card_mul_l2_opNorm (X i)
        refine (mul_le_mul_of_nonneg_right hTr (abs_nonneg _)).trans ?_
        nlinarith only [sq_nonneg (d*‖X i‖-|y (i+h)|),sq_abs (y (i+h))]
      _ = _ := by
        simp only [← Finset.sum_div,Finset.sum_add_distrib,← Finset.mul_sum]
        have he : (∑ i : J[l], (y (i+h))^2)=∑ i : J[l],(y i)^2 :=
          Equiv.sum_comp (Equiv.addRight h) (fun i : J[l] ↦ (y i)^2)
        rw [he]
  unfold crossoverCenterMixedMassLag
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (h i) (norm_nonneg _)

set_option maxHeartbeats 14500000 in
theorem exists_integral_norm_crossoverCenterMixedFrameCoupling_le (k : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ l : ℕ, 2≤l → ∀ {W : ℝ}, 0<W →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
        (y : Ω→J[l]→ℝ), Measurable y → ∀ {B : ℝ}, 0≤B →
      Integrable (fun ω ↦ ∑ i,(y ω i)^2) ν → (∫ ω,∑ i,(y ω i)^2 ∂ν)≤B →
      let ρ := crossoverHierarchicalFrameCoupling l 0 W (k+1)
      let X (z : Pair[l,k]) (i : J[l]) := hermitianMatrixOfCoordinates (ginibreFrameCloseCoordinates z.1 i)
      let Y (z : Pair[l,k]) (i : J[l]) := hermitianMatrixOfCoordinates (z.2 i)
      let E (z : Ω×Pair[l,k]) := ‖crossoverCenterMixedMassLag (X z.2) (y z.1)-
        crossoverCenterMixedMassLag (Y z.2) (y z.1)‖
      Integrable E (ν.prod ρ) ∧ (∫ z,E z ∂ν.prod ρ)≤C*(1+B)/Real.sqrt W := by
  obtain ⟨A,hA,B₀,hB₀,H⟩ := exists_crossoverSourcePositiveCoupling_energy (k+1) (δ:=1) zero_lt_one le_rfl
  obtain ⟨D,hD,hSum⟩ := exists_sum_norm_crossoverCenterPhysicalMixedLag_le
  let d : ℝ := ((k+1:ℕ):ℝ)
  refine ⟨D*(d^2*A+1),by positivity,?_⟩
  intro l hl W hW Ω inst ν instp y hy B hB hI hB' ρ X Y E
  let K := ginibreCyclicComplexRowCovariance l 0 W
  have hK : K.PosDef :=
    (ginibreCyclicComplexRowCovariance_bounds (q:=0) (δ:=1) le_rfl zero_lt_one (by norm_num) hW l).1
  let _ : IsProbabilityMeasure ρ := isProbabilityMeasure_crossoverHierarchicalFrameCoupling l 0 W hK (k+1)
  let s := Real.sqrt W
  have hs : 0<s := Real.sqrt_pos.mpr hW
  let U (z : Pair[l,k]) (i : J[l]) := s • (X z i-Y z i)
  let R (z : Pair[l,k]) := ∑ i,‖U z i‖^2
  have hRX (z : Pair[l,k]) (i : J[l]) : U z i =
      hermitianMatrixOfCoordinates (s • ginibreFrameCloseCoordinates z.1 i)-hermitianMatrixOfCoordinates (s • z.2 i) := by
    change s • ((hermitianMatrixOfCoordinatesLinear (k+1)) (ginibreFrameCloseCoordinates z.1 i)-
      (hermitianMatrixOfCoordinatesLinear (k+1)) (z.2 i))=_
    rw [smul_sub,← map_smul,← map_smul]
    rfl
  have hR : Integrable R ρ ∧ (∫ z,R z ∂ρ)≤A := by
    simpa only [R,hRX,s] using (H (by omega : 1≤l) le_rfl (by norm_num) hW).1
  let T (z : Ω) := ∑ i,(y z i)^2
  have hU (i : J[l]) : Measurable (fun z ↦ U z i) := by
    simp only [U,X,Y]
    exact (((continuous_hermitianMatrixOfCoordinates _).measurable.comp
      (((measurable_pi_apply i).comp measurable_ginibreFrameCloseCoordinates).comp measurable_fst)).sub
      ((continuous_hermitianMatrixOfCoordinates _).measurable.comp
        ((measurable_pi_apply i).comp measurable_snd))).const_smul s
  have hE (z : Ω×Pair[l,k]) : E z=s⁻¹*‖crossoverCenterMixedMassLag (U z.2) (y z.1)‖ := by
    change _=s⁻¹*‖crossoverCenterMixedMassLag (fun i ↦ s • (X z.2 i-Y z.2 i)) (y z.1)‖
    rw [crossoverCenterMixedMassLag_smul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hs.le,
      ← mul_assoc,inv_mul_cancel₀ hs.ne',one_mul]
    exact congrArg norm (crossoverCenterMixedMassLag_sub (X z.2) (Y z.2) (y z.1))
  have hEm : Measurable E := by
    rw [show E=_ from funext hE]
    exact (continuous_crossoverCenterMixedMassLag.measurable.comp
      (((measurable_pi_iff.2 hU).comp measurable_snd).prodMk (hy.comp measurable_fst))).norm.const_mul _
  let F (z : Ω×Pair[l,k]) := (D/s)*(d^2*R z.2+T z.1)
  have hF : Integrable F (ν.prod ρ) := ((hR.1.comp_snd ν).const_mul (d^2) |>.add
    (hI.comp_fst ρ)).const_mul _
  have hBound (z : Ω×Pair[l,k]) : E z≤F z := by
    rw [hE]
    refine (mul_le_mul_of_nonneg_left (norm_crossoverCenterMixedMassLag_le (U z.2) (y z.1)) (inv_nonneg.mpr hs.le)).trans ?_
    have h := hSum l (by omega)
    have hn : 0≤d^2*R z.2+T z.1 := by unfold R T; positivity
    change s⁻¹*((∑ j : J[l],‖crossoverCenterPhysicalMixedLag j‖)*
      ((d^2*R z.2+T z.1)/2))≤F z
    calc
      _ ≤ s⁻¹*(D*((d^2*R z.2+T z.1)/2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (div_nonneg hn (by norm_num)))
          (inv_nonneg.mpr hs.le)
      _ ≤ s⁻¹*(D*(d^2*R z.2+T z.1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (div_le_self hn (by norm_num)) hD.le)
          (inv_nonneg.mpr hs.le)
      _ = F z := by unfold F; ring
  have hIE : Integrable E (ν.prod ρ) :=
    hF.mono' hEm.aestronglyMeasurable (.of_forall fun z ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hBound z)
  refine ⟨hIE,(integral_mono hIE hF hBound).trans ?_⟩
  unfold F
  rw [integral_const_mul,integral_add ((hR.1.comp_snd ν).const_mul _) (hI.comp_fst ρ),integral_const_mul]
  have hRs : (∫ z : Ω×Pair[l,k], R z.2 ∂ν.prod ρ)=∫ z,R z ∂ρ := by
    have hP : MeasurePreserving (Prod.snd : Ω×Pair[l,k]→Pair[l,k]) (ν.prod ρ) ρ := measurePreserving_snd
    have hA : AEStronglyMeasurable R ((ν.prod ρ).map Prod.snd) := by
      rw [hP.map_eq]
      exact hR.1.aestronglyMeasurable
    rw [← integral_map hP.measurable.aemeasurable hA,hP.map_eq]
  have hTs : (∫ z : Ω×Pair[l,k], T z.1 ∂ν.prod ρ)=∫ z,T z ∂ν := by
    have hP : MeasurePreserving (Prod.fst : Ω×Pair[l,k]→Ω) (ν.prod ρ) ν := measurePreserving_fst
    have hA : AEStronglyMeasurable T ((ν.prod ρ).map Prod.fst) := by
      rw [hP.map_eq]
      exact hI.aestronglyMeasurable
    rw [← integral_map hP.measurable.aemeasurable hA,hP.map_eq]
  rw [hRs,hTs]
  refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hR.2 (sq_nonneg d)) hB')
    (by positivity : 0≤D/s)).trans ?_
  have ht : d^2*A+B≤(d^2*A+1)*(1+B) := by nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg d) hA) hB]
  exact (mul_le_mul_of_nonneg_left ht (by positivity : 0≤D/s)).trans_eq (by unfold s; ring)

end NHBandPoisson
