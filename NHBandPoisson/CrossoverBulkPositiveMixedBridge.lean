module

public import NHBandPoisson.CrossoverBulkPositiveMixedGaussian
public import NHBandPoisson.CrossoverSourcePositiveCouplingEnergy
public import NHBandPoisson.CrossoverSourcePositiveGaussianCoordinates
public import NHBandPoisson.GinibrePositiveFrameLocalExpansion

/-! The mixed trace limit survives closure of the positive frame
under the bulk hierarchical coupling. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Topology BigOperators Fin.CommRing Matrix.Norms.L2Operator ComplexOrder

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J[" l "]" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "Coord" => HermitianMatrixCoordinates (k+1)
local notation "Pair[" l "]" => (Fin l→Coord)×(J[l]→Coord)
local notation "Grid[" l "]" => J[l]×(F×F)→ℝ
local notation "γ[" l "]" => Measure.pi (fun _ : J[l]×(F×F) ↦ gaussianReal 0 1)

def crossoverBulkMixedMassLag (a : J[l]→ℂ) (X : J[l]→M) (y : J[l]→ℝ) : ℂ :=
  crossoverBulkMixedScalarLag a (fun i ↦ (X i).trace.re) y

private theorem crossoverBulkMixedMassLag_sub (a : J[l]→ℂ) (X Y : J[l]→M) (y : J[l]→ℝ) :
    crossoverBulkMixedMassLag a (fun i ↦ X i-Y i) y=crossoverBulkMixedMassLag a X y-
      crossoverBulkMixedMassLag a Y y := by
  simp only [crossoverBulkMixedMassLag,crossoverBulkMixedScalarLag,Matrix.trace_sub,Complex.sub_re,
    Complex.ofReal_sub,sub_mul,Finset.sum_sub_distrib,mul_sub]

private theorem crossoverBulkMixedMassLag_smul (a : J[l]→ℂ) (s : ℝ) (X : J[l]→M) (y : J[l]→ℝ) :
    crossoverBulkMixedMassLag a (fun i ↦ s • X i) y=(s:ℂ)*crossoverBulkMixedMassLag a X y := by
  have h (i : J[l]) : ((s • X i).trace.re:ℂ)=(s:ℂ)*((X i).trace.re:ℂ) := by
    rw [Matrix.trace_smul,Complex.smul_re,smul_eq_mul,Complex.ofReal_mul]
  simp only [crossoverBulkMixedMassLag,crossoverBulkMixedScalarLag,h,mul_assoc,← Finset.mul_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem continuous_crossoverBulkMixedMassLag (a : J[l]→ℂ) :
    Continuous (fun z : (J[l]→M)×(J[l]→ℝ) ↦ crossoverBulkMixedMassLag a z.1 z.2) := by
  unfold crossoverBulkMixedMassLag crossoverBulkMixedScalarLag
  refine continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_finsetSum _ fun i _ ↦ ?_)
  exact (Complex.continuous_ofReal.comp (Complex.continuous_re.comp
    (continuous_id.matrix_trace.comp ((continuous_apply i).comp continuous_fst)))).mul
    (Complex.continuous_ofReal.comp ((continuous_apply (i+j)).comp continuous_snd))

private theorem norm_crossoverBulkMixedMassLag_le (a : J[l]→ℂ) (X : J[l]→M) (y : J[l]→ℝ) :
    ‖crossoverBulkMixedMassLag a X y‖≤
      (∑ j,‖a j‖)*(((k+1:ℝ)^2*(∑ i,‖X i‖^2)+∑ i,(y i)^2)/2) := by
  have hAt (j : J[l]) :
      ‖∑ i : J[l],((X i).trace.re:ℂ)*(y (i+j):ℂ)‖≤
        ((k+1:ℝ)^2*(∑ i,‖X i‖^2)+∑ i,(y i)^2)/2 := by
    calc
      _ ≤ ∑ i : J[l],|(X i).trace.re| * |y (i+j)| := by
        simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs] using
          norm_sum_le Finset.univ (fun i : J[l] ↦ ((X i).trace.re:ℂ)*(y (i+j):ℂ))
      _ ≤ ∑ i : J[l],(((k+1:ℝ)*‖X i‖)^2+(y (i+j))^2)/2 := by
        apply Finset.sum_le_sum
        intro i _
        have h := norm_trace_le_card_mul_l2_opNorm (X i)
        refine (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans ?_
        nlinarith only [sq_nonneg ((k+1:ℝ)*‖X i‖-|y (i+j)|),sq_abs (y (i+j))]
      _ = _ := by
        simp only [mul_pow,← Finset.sum_div,Finset.sum_add_distrib,← Finset.mul_sum]
        rw [show (∑ i : J[l],(y (i+j))^2)=∑ i : J[l],(y i)^2 from Equiv.sum_comp (Equiv.addRight j) (fun i ↦ (y i)^2)]
  unfold crossoverBulkMixedMassLag crossoverBulkMixedScalarLag
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ ↦ by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hAt j) (norm_nonneg _)

set_option maxHeartbeats 8000000 in
theorem tendsto_measureReal_crossoverBulkMixedPositiveFrameBridge_norm_gt
    {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1)
    (q W : ℕ→ℝ) (hW : Tendsto W atTop atTop) (hBulk : ∀ᶠ n in atTop,0≤q n ∧ q n≤1-δ)
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)] (ν : ∀ n,Measure (Ω n))
    [∀ n,IsProbabilityMeasure (ν n)] (l : ℕ→ℕ) (hl : Tendsto l atTop atTop)
    (a : ∀ n,J[l n]→ℂ) {C : ℝ} (hC : 0≤C) (hCoeff : ∀ᶠ n in atTop,(∑ j,‖a n j‖)≤C)
    (y : ∀ n,Ω n→J[l n]→ℝ) (hy : ∀ n,Measurable (y n))
    {B : ℝ} (_hB : 0≤B) (hEnergy : ∀ᶠ n in atTop,Integrable (fun x ↦ ∑ i,(y n x i)^2) (ν n) ∧
      (∫ x,∑ i,(y n x i)^2 ∂ν n)≤B) {ε : ℝ} (hε : 0<ε) :
    let ρ (n : ℕ) := crossoverHierarchicalFrameCoupling (l n) (q n) (W n) (k+1)
    Tendsto (fun n ↦ ((ν n).prod (ρ n)).real {z : Ω n×Pair[l n] | ε<
      ‖crossoverBulkMixedMassLag (a n) (hermitianMatrixOfCoordinates ∘ ginibreFrameCloseCoordinates z.2.1)
        (y n z.1)‖}) atTop (𝓝 0) := by
  intro ρ
  let μ (n : ℕ) := (ν n).prod (ρ n)
  let X₁ (n : ℕ) (z : Pair[l n]) : J[l n]→M := hermitianMatrixOfCoordinates ∘ ginibreFrameCloseCoordinates z.1
  let X₂ (n : ℕ) (z : Pair[l n]) : J[l n]→M := hermitianMatrixOfCoordinates ∘ z.2
  let P (n : ℕ) (z : Ω n×Pair[l n]) := crossoverBulkMixedMassLag (a n) (X₁ n z.2) (y n z.1)
  let Q (n : ℕ) (z : Ω n×Pair[l n]) := crossoverBulkMixedMassLag (a n) (X₂ n z.2) (y n z.1)
  let s (n : ℕ) := Real.sqrt (W n)
  let T (n : ℕ) := crossoverSourceFilteredHermitian (k:=k+1) (L:=l n+1) (Finset.range (l n+1))
    (crossoverScalarARWeight (q n) (l n+1))
  have hQ : Tendsto (fun n ↦ (μ n).real {z | ε/2<‖Q n z‖}) atTop (𝓝 0) := by
    apply (tendsto_measureReal_crossoverBulkMixedUnrestrictedGrid_norm_gt hδ hδ₁ q W hW hBulk
      ν k l a hC hCoeff y hy hEnergy (half_pos hε)).congr'
    filter_upwards [hl.eventually_ge_atTop 1,hBulk,hW.eventually_gt_atTop 0] with n hL hq hWn
    have hk := (ginibreCyclicComplexRowCovariance_bounds hq.1 hδ hq.2 hWn (l n)).1
    let : IsProbabilityMeasure (ρ n) := isProbabilityMeasure_crossoverHierarchicalFrameCoupling
      (l n) (q n) (W n) hk (k+1)
    let U (z : Pair[l n]) (i : J[l n]) := hermitianMatrixOfCoordinates (s n • z.2 i)
    let V (z : Ω n×(J[l n]→M)) := ((s n)⁻¹:ℂ)*crossoverBulkMixedMassLag (a n) z.2 (y n z.1)
    let E : Set (Ω n×(J[l n]→M)) := {z | ε/2<‖V z‖}
    have hU : Measurable U := measurable_pi_iff.mpr fun i ↦
      (continuous_hermitianMatrixOfCoordinates _).measurable.comp
        (((measurable_pi_apply i).comp measurable_snd).const_smul (s n))
    have hT : Measurable (T n) := measurable_pi_iff.mpr fun i ↦
      (continuous_crossoverSourceFilteredHermitian _ _ i).measurable
    have hV : Measurable V := ((continuous_crossoverBulkMixedMassLag (a n)).measurable.comp
      (measurable_snd.prodMk ((hy n).comp measurable_fst))).const_mul _
    have hE : MeasurableSet E := measurableSet_lt measurable_const hV.norm
    have hMap : ((ν n).prod γ[l n]).map (Prod.map id (T n))=(μ n).map (Prod.map id U) := by
      change ((ν n).prod γ[l n]).map (Prod.map id (T n))=
        ((ν n).prod (ρ n)).map (Prod.map id U)
      rw [← Measure.map_prod_map (ν n) γ[l n] measurable_id hT,
        ← Measure.map_prod_map (ν n) (ρ n) measurable_id hU,
        show (ρ n).map U=γ[l n].map (T n) from
          map_crossoverSource_standardizedUnrestrictedFrame_eq_FrobeniusFilter (k:=k)
            hq.1 hδ hδ₁ hq.2 hWn (by omega)]
    have hRight : (Prod.map id U) ⁻¹' E={z : Ω n×Pair[l n] | ε/2<‖Q n z‖} := by
      ext z
      have hScale : U z.2=fun i ↦ s n • X₂ n z.2 i := funext fun i ↦
        (hermitianMatrixOfCoordinatesLinear (k+1)).map_smul _ _
      change (ε/2<‖((s n)⁻¹:ℂ)*crossoverBulkMixedMassLag (a n) (U z.2) (y n z.1)‖)↔_
      rw [hScale,crossoverBulkMixedMassLag_smul,← mul_assoc,inv_mul_cancel₀
        (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hWn).ne'),one_mul]
      rfl
    rw [← hRight]
    change ((ν n).prod γ[l n]).real ((Prod.map id (T n)) ⁻¹' E)=(μ n).real ((Prod.map id U) ⁻¹' E)
    rw [Measure.real,Measure.real,← Measure.map_apply (measurable_id.prodMap hT) hE,
      ← Measure.map_apply (measurable_id.prodMap hU) hE,hMap]
  obtain ⟨A,hA,_,_,hE⟩ := exists_crossoverSourcePositiveCoupling_energy (k+1) hδ hδ₁
  let D := C*((k+1:ℝ)^2*A+B)
  have hErr : ∀ᶠ n in atTop,(μ n).real {z | ε/2<‖P n z-Q n z‖}≤(D/ε)/(s n) := by
    filter_upwards [hl.eventually_ge_atTop 1,hBulk,hW.eventually_gt_atTop 0,hCoeff,hEnergy] with n hL hq hWn hc he
    have hK : (ginibreCyclicComplexRowCovariance (l n) (q n) (W n)).PosDef :=
      (ginibreCyclicComplexRowCovariance_bounds hq.1 hδ hq.2 hWn (l n)).1
    let : IsProbabilityMeasure (ρ n) := isProbabilityMeasure_crossoverHierarchicalFrameCoupling
      (l n) (q n) (W n) hK (k+1)
    let : IsProbabilityMeasure (μ n) := inferInstanceAs (IsProbabilityMeasure ((ν n).prod (ρ n)))
    let U (z : Pair[l n]) (i : J[l n]) := s n • (X₁ n z i-X₂ n z i)
    let E (z : Pair[l n]) := ∑ i,‖U z i‖^2
    let E₂ (z : Ω n) := ∑ i,(y n z i)^2
    have hU (z : Pair[l n]) (i : J[l n]) : U z i=
        hermitianMatrixOfCoordinates (s n • ginibreFrameCloseCoordinates z.1 i)-
          hermitianMatrixOfCoordinates (s n • z.2 i) := by
      change s n • ((hermitianMatrixOfCoordinatesLinear (k+1)) (ginibreFrameCloseCoordinates z.1 i)-
        (hermitianMatrixOfCoordinatesLinear (k+1)) (z.2 i))=_
      rw [smul_sub,← map_smul,← map_smul]
      rfl
    have hU₀ : Integrable E (ρ n) ∧ (∫ z,E z ∂ρ n)≤A := by
      simpa only [E,hU,s] using (hE hL hq.1 hq.2 hWn).1
    have hs : 0<s n := Real.sqrt_pos.mpr hWn
    let upper (z : Ω n×Pair[l n]) := (C/(2*s n))*((k+1:ℝ)^2*E z.2+E₂ z.1)
    have hUpper : Integrable upper (μ n) :=
      (((hU₀.1.comp_snd (ν n)).const_mul _).add (he.1.comp_fst (ρ n))).const_mul _
    have hErr (z : Ω n×Pair[l n]) : ‖P n z-Q n z‖≤upper z := by
      have hEq : crossoverBulkMixedMassLag (a n) (U z.2) (y n z.1)=
          (s n:ℂ)*(P n z-Q n z) := by
        change crossoverBulkMixedMassLag (a n) (fun i ↦ s n • (X₁ n z.2 i-X₂ n z.2 i)) (y n z.1)=_
        rw [crossoverBulkMixedMassLag_smul,crossoverBulkMixedMassLag_sub]
      have hInv : P n z-Q n z=((s n:ℂ)⁻¹)*crossoverBulkMixedMassLag (a n) (U z.2) (y n z.1) := by
        rw [hEq,← mul_assoc,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hs.ne'),one_mul]
      rw [hInv,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hs.le]
      refine (mul_le_mul_of_nonneg_left (norm_crossoverBulkMixedMassLag_le (a n) (U z.2) (y n z.1))
        (inv_nonneg.mpr hs.le)).trans ?_
      change (s n)⁻¹*((∑ j,‖a n j‖)*(((k+1:ℝ)^2*E z.2+E₂ z.1)/2))≤_
      have h := mul_le_mul_of_nonneg_right hc (by unfold E E₂; positivity :
        0≤((k+1:ℝ)^2*E z.2+E₂ z.1)/2)
      refine (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hs.le)).trans_eq ?_
      unfold upper
      ring
    have hIntUpper : (∫ z,upper z ∂μ n)≤D/(2*s n) := by
      unfold upper μ
      rw [integral_const_mul,integral_add ((hU₀.1.comp_snd (ν n)).const_mul _) (he.1.comp_fst (ρ n)),
        integral_const_mul]
      change (C/(2*s n))*((k+1:ℝ)^2*(∫ z : Ω n×Pair[l n],E z.2 ∂(ν n).prod (ρ n))+
        (∫ z : Ω n×Pair[l n],E₂ z.1 ∂(ν n).prod (ρ n)))≤_
      rw [integral_fun_snd,integral_fun_fst,probReal_univ,probReal_univ,one_smul,one_smul]
      exact (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hU₀.2 (sq_nonneg _)) he.2)
        (by positivity)).trans_eq (by unfold D; ring)
    have hEv : (μ n).real {z | ε/2<‖P n z-Q n z‖}≤(μ n).real {z | ε/2≤upper z} :=
      measureReal_mono (fun z hz ↦ (show ε/2<‖P n z-Q n z‖ from hz).le.trans (hErr z))
    have hMk := mul_meas_ge_le_integral_of_nonneg (ae_of_all (μ n) (fun z ↦ by unfold upper E E₂; positivity))
      hUpper (ε/2)
    refine hEv.trans (le_of_mul_le_mul_left (hMk.trans (hIntUpper.trans_eq ?_)) (half_pos hε))
    field_simp [hε.ne',hs.ne']
  have hRate := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hW)).const_mul (D/ε)
  have hSmall : Tendsto (fun n ↦ (μ n).real {z | ε/2<‖P n z-Q n z‖}) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) hErr ?_
    simpa only [s,Function.comp_apply,div_eq_mul_inv,mul_zero] using hRate
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ (by simpa using hSmall.add hQ)
  filter_upwards [hl.eventually_ge_atTop 1,hBulk,hW.eventually_gt_atTop 0] with n hL hq hWn
  have hK := (ginibreCyclicComplexRowCovariance_bounds hq.1 hδ hq.2 hWn (l n)).1
  let : IsProbabilityMeasure (ρ n) := isProbabilityMeasure_crossoverHierarchicalFrameCoupling
    (l n) (q n) (W n) hK (k+1)
  let : IsProbabilityMeasure (μ n) := inferInstanceAs (IsProbabilityMeasure ((ν n).prod (ρ n)))
  refine (measureReal_mono (μ:=μ n) (s₂:={z | ε/2<‖P n z-Q n z‖}∪{z | ε/2<‖Q n z‖}) ?_).trans
    (measureReal_union_le _ _)
  intro z hz
  by_contra! hout
  have h := (norm_add_le (P n z-Q n z) (Q n z)).trans
    (add_le_add (le_of_not_gt fun H ↦ hout (Or.inl H)) (le_of_not_gt fun H ↦ hout (Or.inr H)))
  rw [sub_add_cancel,add_halves] at h
  exact (show ε<‖P n z‖ from hz).not_ge h

end NHBandPoisson
