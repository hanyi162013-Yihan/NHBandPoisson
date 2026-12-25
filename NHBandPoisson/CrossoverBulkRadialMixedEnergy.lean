module

public import NHBandPoisson.CrossoverBulkRadialMixedTrace
public import NHBandPoisson.CrossoverBulkPhysicalMixedKernel
public import NHBandPoisson.CrossoverBulkCompactTraceStencils
public import NHBandPoisson.CrossoverBulkPositiveCouplingCoordinateEnergy

/-! The mixed radial trace only needs the ordinary positive
and compact squared energies on the neighboring-site stencils. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped BigOperators Kronecker Fin.CommRing Fin.IntCast Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J[" l "]" => Fin (l+1)
local notation "J" => J[l]
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "P" => Matrix (F×F) (F×F) ℂ
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "Block" => GinibreSpecialLinearBlocks M

theorem crossoverFlavorPartialTrace_linearTensor (T : GinibreShiftedTensorTerm l F F) (i : J) :
    crossoverFlavorPartialTrace (T.linearTensor i)=T.scalar •
      ((T.linearLeft i).trace • T.flatRight+T.flatLeft.trace • T.linearRight i) := by
  ext s t
  simp only [crossoverFlavorPartialTrace,GinibreShiftedTensorTerm.linearTensor,Matrix.smul_apply,
    Matrix.add_apply,Matrix.kronecker_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.sum_mul,Matrix.trace,Matrix.diag_apply]

private theorem norm_crossoverBulkCompactTraceStencil_le_one (q : ℝ) (hq : 0≤q) (hq₁ : q≤1)
    (c : Fin 9) (s : Fin 3) :
    ‖(-Complex.I)*(crossoverBulkCompactTraceStencil q c s:ℂ)‖≤1 := by
  fin_cases c <;> fin_cases s <;>
    simp [crossoverBulkCompactTraceStencil,abs_of_nonneg hq] <;> linarith

private theorem sum_sq_norm_crossoverBulkCompactLinearStencil_le
    (a : ℂ) (ha : ‖a‖^2≤1) (R V Y : J→M) (A B : J→Block) (hY : ∀ i,(Y i).IsHermitian) (c : Fin 9) :
    let T := ginibreRingScalarDeterminantTerms a R
      (fun i ↦ ((‖a‖^2:ℝ):ℂ) • crossoverBulkScalarAngularLinear Y i)
      V (fun i ↦ (-Complex.I) • Y i) A B
    (∑ i,‖(T c).linearRight i‖^2)≤9*∑ i,‖Y i‖^2 := by
  intro T
  let q := ‖a‖^2
  let s (v : Fin 3) : J := Int.cast (crossoverBulkTraceStencilOffset v)
  have h (i : J) : ‖(T c).linearRight i‖≤∑ v,‖Y (i+s v)‖ := by
    have h := ginibreRingScalarDeterminantTerms_linearRight_compact_eq a R V Y A B hY c i
    change (T c).linearRight i=∑ v,(-Complex.I*(crossoverBulkCompactTraceStencil q c v:ℂ)) • Y (i+s v) at h
    rw [h]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ ↦ ?_)
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_crossoverBulkCompactTraceStencil_le_one q (sq_nonneg _) ha c v)
  have hSq (i : J) : ‖(T c).linearRight i‖^2≤3*∑ v,‖Y (i+s v)‖^2 := by
    have hV := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
      (fun v ↦ ‖Y (i+s v)‖) (fun _ ↦ (1:ℝ))
    simp only [mul_one,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hV
    rw [mul_comm _ 3] at hV
    exact (pow_le_pow_left₀ (norm_nonneg _) (h i) 2).trans hV
  calc
    _ ≤ ∑ i,3*∑ v,‖Y (i+s v)‖^2 := Finset.sum_le_sum fun i _ ↦ hSq i
    _ = _ := by
      rw [← Finset.mul_sum,Finset.sum_comm]
      have hRot (v : Fin 3) : (∑ i : J,‖Y (i+s v)‖^2)=∑ i,‖Y i‖^2 :=
        Equiv.sum_comp (Equiv.addRight (s v)) (fun i ↦ ‖Y i‖^2)
      simp only [hRot,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      ring

set_option maxHeartbeats 8000000 in
theorem exists_sum_sq_norm_crossoverBulkPhysicalMixedPartialTrace_le  :
    ∃ C : ℝ,0≤C ∧ ∀ (l : ℕ) (a : ℂ),‖a‖≤1 →
      ∀ (R V Y : J[l]→M) (A : J[l]→Block) (x : J[l]→X) (_hY : ∀ i,(Y i).IsHermitian) (c : Fin 9),
      let B (i : J[l]) := crossoverBulkPhysicalSpecialLinear (x ((finRotate (l+1)).symm i)) (x i)
      let T := ginibreRingScalarDeterminantTerms a R
        (fun i ↦ ((‖a‖^2:ℝ):ℂ) • crossoverBulkScalarAngularLinear Y i)
        V (fun i ↦ (-Complex.I) • Y i) A B
      (∑ i,‖crossoverFlavorPartialTrace ((T c).linearTensor i)‖^2)≤
        C*((∑ i,‖x i‖^2)+(∑ i,‖Y i‖^2)) := by
  let p (c : Fin 9) := (((Matrix.traceLinearMap F ℝ ℂ).comp
    (crossoverBulkPhysicalPositiveLinearStencil (k:=k) c)).toContinuousLinearMap)
  let D := ∑ c,‖p c‖
  have hD : 0≤D := by unfold D; positivity
  let C := 6*D^2+18*(k+1:ℝ)^2
  refine ⟨C,by unfold C; positivity,?_⟩
  intro l a ha R V Y A x hY c B T
  have hq₁ : ‖a‖^2≤1 := by simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg a) ha 2
  have hFlat : (T c).flatLeft=crossoverBulkFlatLeftScalar c • (1:M) ∧
    (T c).flatRight=crossoverBulkFlatRightScalar a c • (1:M) ∧
    (T c).scalar=crossoverBulkTermScalar a c := ginibreRingScalarDeterminantTerms_flat_scalars a R _ V _ A B c
  have hL (i : J[l]) : (T c).linearLeft i=
      crossoverBulkPhysicalPositiveLinearStencil c (crossoverBulkPositiveNeighborField x i) :=
    ginibreRingScalarDeterminantTerms_linearLeft_positive_stencil a R _ V _ A x c i
  have hℓ : ‖crossoverBulkFlatLeftScalar c‖≤1 := by
    fin_cases c <;> norm_num [crossoverBulkFlatLeftScalar,norm_div]
  have hr : ‖crossoverBulkFlatRightScalar a c‖≤1 := by
    fin_cases c <;> try simp [crossoverBulkFlatRightScalar]
    rw [← Complex.ofReal_pow,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr hq₁)]
    linarith only [sq_nonneg ‖a‖]
  have hs : ‖crossoverBulkTermScalar a c‖≤1 := by
    fin_cases c <;> simp [crossoverBulkTermScalar,ha]
  have hp : ‖p c‖≤D := Finset.single_le_sum (fun j _ ↦ norm_nonneg (p j)) (Finset.mem_univ c)
  have hDim : (1:M).trace=(k:ℂ)+1 := by simp
  have hDim' : ‖(k:ℂ)+1‖=(k+1:ℝ) := by rw [← Nat.cast_one,← Nat.cast_add,Complex.norm_natCast,Nat.cast_add,Nat.cast_one]
  have hPt (i : J[l]) : ‖crossoverFlavorPartialTrace ((T c).linearTensor i)‖≤
      D*‖crossoverBulkPositiveNeighborField x i‖+(k+1:ℝ)*‖(T c).linearRight i‖ := by
    rw [crossoverFlavorPartialTrace_linearTensor,hFlat.1,hFlat.2.1,hFlat.2.2,norm_smul,
      Matrix.trace_smul,smul_eq_mul,hDim]
    refine (mul_le_of_le_one_left (norm_nonneg _) hs).trans ((norm_add_le _ _).trans ?_)
    simp only [norm_smul,norm_mul,norm_one,mul_one,hDim']
    apply add_le_add
    · have hTr : ‖((T c).linearLeft i).trace‖≤D*‖crossoverBulkPositiveNeighborField x i‖ := by
        rw [hL i]
        exact ((p c).le_opNorm _).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
      exact (mul_le_of_le_one_right (norm_nonneg _) hr).trans hTr
    · exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity) hℓ) (norm_nonneg _)
  have hSq (i : J[l]) : ‖crossoverFlavorPartialTrace ((T c).linearTensor i)‖^2≤
      2*D^2*‖crossoverBulkPositiveNeighborField x i‖^2+2*(k+1:ℝ)^2*‖(T c).linearRight i‖^2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (hPt i) 2).trans (by
      nlinarith only [sq_nonneg (D*‖crossoverBulkPositiveNeighborField x i‖-(k+1:ℝ)*‖(T c).linearRight i‖)])
  have hSumL := sum_sq_norm_crossoverBulkPositiveNeighborField_le x
  have hSumR := sum_sq_norm_crossoverBulkCompactLinearStencil_le a hq₁ R V Y A B hY c
  refine (Finset.sum_le_sum fun i _ ↦ hSq i).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left hSumL (by positivity))
    (mul_le_mul_of_nonneg_left hSumR (by positivity))).trans ?_
  unfold C
  have hY₀ : 0≤∑ i : J[l],‖Y i‖^2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hx₀ : 0≤∑ i : J[l],‖x i‖^2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  nlinarith only [mul_nonneg (sq_nonneg D) hY₀,mul_nonneg (sq_nonneg (k+1:ℝ)) hx₀]

set_option maxHeartbeats 7900000 in
theorem exists_memLp_and_integral_sq_crossoverBulkPhysicalMixedPartialTrace_le :
    ∃ C : ℝ,0≤C ∧ ∀ (l : ℕ) (a : ℂ),‖a‖≤1 →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
      (R V Y : Ω→J[l]→M) (A : Ω→J[l]→Block) (x : Ω→J[l]→X),
      Measurable Y → Measurable x → (∀ z i,(Y z i).IsHermitian) →
      Integrable (fun z ↦ ∑ i,‖x z i‖^2) μ → Integrable (fun z ↦ ∑ i,‖Y z i‖^2) μ →
      let B (z : Ω) (i : J[l]) := crossoverBulkPhysicalSpecialLinear
        (x z ((finRotate (l+1)).symm i)) (x z i)
      let T (z : Ω) := ginibreRingScalarDeterminantTerms a (R z)
        (fun i ↦ ((‖a‖^2:ℝ):ℂ) • crossoverBulkScalarAngularLinear (Y z) i)
        (V z) (fun i ↦ (-Complex.I) • Y z i) (A z) (B z)
      ∀ (c : Fin 9) (s t : F) (b : Bool),
      let H (i : J[l]) (z : Ω) := crossoverFlavorPartialTrace ((T z c).linearTensor i)
      let f (i : J[l]) (z : Ω) := if b then (H i z s t).im else (H i z s t).re
      (∀ i,MemLp (f i) 2 μ) ∧
        (∑ i,∫ z,(f i z)^2 ∂μ)≤C*((∫ z,∑ i,‖x z i‖^2 ∂μ)+(∫ z,∑ i,‖Y z i‖^2 ∂μ)) := by
  obtain ⟨C,hC,hBound⟩ := exists_sum_sq_norm_crossoverBulkPhysicalMixedPartialTrace_le (k:=k)
  refine ⟨C,hC,?_⟩
  intro l a ha Ω iΩ μ R V Y A x hY hx hHerm hX₂ hY₂ B T c s t b H f
  have hLeft (i : J[l]) : Measurable (fun z ↦ (T z c).linearLeft i) := by
    have h (z : Ω) : (T z c).linearLeft i=crossoverBulkPhysicalPositiveLinearStencil c
        (crossoverBulkPositiveNeighborField (x z) i) :=
      ginibreRingScalarDeterminantTerms_linearLeft_positive_stencil a (R z) _ (V z) _ (A z) (x z) c i
    simp only [h]
    exact (crossoverBulkPhysicalPositiveLinearStencil c).toContinuousLinearMap.continuous.measurable.comp
      ((measurable_pi_apply i).comp (measurable_crossoverBulkPositiveNeighborField hx))
  have hRight (i : J[l]) : Measurable (fun z ↦ (T z c).linearRight i) := by
    have h (z : Ω) : (T z c).linearRight i=
        ∑ v,((-Complex.I)*(crossoverBulkCompactTraceStencil (‖a‖^2) c v:ℂ)) •
          Y z (i+Int.cast (crossoverBulkTraceStencilOffset v)) :=
      ginibreRingScalarDeterminantTerms_linearRight_compact_eq a (R z) (V z) (Y z) (A z) (B z) (hHerm z) c i
    simp only [h]
    exact Finset.measurable_sum _ fun v _ ↦
      ((measurable_pi_apply (i+Int.cast (crossoverBulkTraceStencilOffset v))).comp hY).const_smul
        ((-Complex.I)*(crossoverBulkCompactTraceStencil (‖a‖^2) c v:ℂ))
  have hH (i : J[l]) : Measurable (H i) := by
    have hFlat (z : Ω) : (T z c).flatLeft=crossoverBulkFlatLeftScalar c • (1:M) ∧
      (T z c).flatRight=crossoverBulkFlatRightScalar a c • (1:M) ∧
      (T z c).scalar=crossoverBulkTermScalar a c :=
      ginibreRingScalarDeterminantTerms_flat_scalars a (R z) _ (V z) _ (A z) (B z) c
    simp only [H,crossoverFlavorPartialTrace_linearTensor,(hFlat _).1,(hFlat _).2.1,(hFlat _).2.2]
    have hTraceL : Measurable (fun z ↦ ((T z c).linearLeft i).trace) :=
      continuous_id.matrix_trace.measurable.comp (hLeft i)
    have hFlatR : Measurable (fun _ : Ω ↦ crossoverBulkFlatRightScalar a c • (1:M)) := measurable_const
    exact ((hTraceL.smul hFlatR).add
      ((hRight i).const_smul ((crossoverBulkFlatLeftScalar c • (1:M)).trace))).const_smul
      (crossoverBulkTermScalar a c)
  have hf (i : J[l]) : Measurable (f i) := by
    have h := (hH i).eval_matrix (i:=s) (j:=t)
    cases b
    · exact Complex.measurable_re.comp h
    · exact Complex.measurable_im.comp h
  let E (z : Ω) := C*((∑ i,‖x z i‖^2)+(∑ i,‖Y z i‖^2))
  have hE : Integrable E μ := (hX₂.add hY₂).const_mul _
  have hEntry (z : Ω) (i : J[l]) : |f i z|≤‖H i z‖ := by
    let v : EuclideanSpace ℂ F := PiLp.single 2 t 1
    have hv : ‖v‖=1 := by simp [v,PiLp.norm_single]
    have h := (PiLp.norm_apply_le ((EuclideanSpace.equiv F ℂ).symm (H i z *ᵥ ⇑v)) s).trans
      ((H i z).l2_opNorm_mulVec v)
    rw [hv,mul_one] at h
    have hh : ‖H i z s t‖≤‖H i z‖ := by
      simpa [v,PiLp.ofLp_single,Matrix.mulVec_single_one] using h
    apply le_trans _ hh
    cases b
    · exact Complex.abs_re_le_norm _
    · exact Complex.abs_im_le_norm _
  have hSq (z : Ω) (i : J[l]) : (f i z)^2≤‖H i z‖^2 := by
    rw [← sq_abs (f i z)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hEntry z i) 2
  have hSum (z : Ω) : (∑ i,(f i z)^2)≤E z :=
    (Finset.sum_le_sum fun i _ ↦ hSq z i).trans
      (hBound l a ha (R z) (V z) (Y z) (A z) (x z) (hHerm z) c)
  have hI (i : J[l]) : Integrable (fun z ↦ (f i z)^2) μ := by
    refine hE.mono' ((hf i).pow_const 2).aestronglyMeasurable (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (Finset.single_le_sum (f:=fun j : J[l] ↦ (f j z)^2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans (hSum z)
  refine ⟨fun i ↦ (memLp_two_iff_integrable_sq (hf i).aestronglyMeasurable).mpr (hI i),?_⟩
  rw [← integral_finsetSum _ (fun i _ ↦ hI i)]
  refine (integral_mono (integrable_finsetSum _ fun i _ ↦ hI i) hE hSum).trans_eq ?_
  unfold E
  rw [integral_const_mul,integral_add hX₂ hY₂]

end NHBandPoisson
