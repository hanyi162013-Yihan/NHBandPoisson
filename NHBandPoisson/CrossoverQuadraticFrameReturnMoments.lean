module

public import NHBandPoisson.GinibreFrameTransferDensityMoments
public import NHBandPoisson.CrossoverQuadraticFrameRankStep

/-! The next shear return factor has all fixed moments when the
preceding array already carries its quadratic closing weights. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal ComplexOrder

namespace NHBandPoisson

variable {k l : ℕ}
local notation "X" => Fin l→HermitianMatrixCoordinates k
local notation "Y" => Fin l→HermitianMatrixCoordinates (k+1)
local notation "D" => Fin l→ℝ

private theorem abs_ginibreFrameDiagonalDifference_le_transfer {r : ℕ}
    (x : Fin l→HermitianMatrixCoordinates r) (i : Fin (l+1)) (j : FlagLowerEntry r) :
    |ginibreFrameDiagonalDifference x i j|≤2*ginibreFrameClosedDisjointTransferLog 1 x := by
  unfold ginibreFrameDiagonalDifference
  exact (abs_sub _ _).trans ((add_le_add (abs_ginibreFrameFreeDiagonalPrefix_le_transfer x _ i)
    (abs_ginibreFrameFreeDiagonalPrefix_le_transfer x _ i)).trans_eq (by ring))

set_option maxHeartbeats 5300000 in
theorem ginibreFrameHierarchicalDensity_mul_return_pow_le
    {q δ W : ℝ} (hq : 0≤q) (hδ : 0<δ) (hBulk : q≤1-δ) (hW : 0<W) (p : ℕ) (y : Y) :
    let x := (ginibreFrameRankReadout y).1
    let a := (ginibreFrameRankReadout y).2.1
    let R := ginibreRowConstraintDensityRatio (ginibreCyclicComplexRowCovariance l q W) (ginibreFrameClosingRowWeight a x)
    let b := 2/min (2/3:ℝ) (2*δ)
    let t := 4*(Fintype.card (FlagLowerEntry k):ℝ)+4*(k:ℝ)*p
    ginibreFrameHierarchicalDensity l q W k x*(ENNReal.ofReal R)^p≤
      ENNReal.ofReal (b^(ginibreTriangularDimension k+k*p))*
        ENNReal.ofReal (Real.exp (t*ginibreFrameClosedDisjointTransferLog 1 y)) := by
  intro x a R b t
  let w := (ginibreFrameRankReadout y).2.2
  let H := ginibreFrameClosedDisjointTransferLog 1 y
  let u := ginibreFrameClosingRowWeightExponent a x
  have hy : ginibreFrameRankAssemble x a w=y := ginibreFrameRankAssemble_readout y
  have hb : 0≤b := by unfold b; positivity
  have hH : 0≤H := ginibreFrameClosedDisjointTransferLog_nonneg 1 y
  have hD (i : Fin (l+1)) (j : FlagLowerEntry k) : |ginibreFrameDiagonalDifference x i j|≤2*H := by
    rw [← ginibreFrameDiagonalDifference_assemble_leading x a w,hy]
    exact abs_ginibreFrameDiagonalDifference_le_transfer y i _
  have hU (i : Fin (l+1)) (j : Fin k) : |u i j|≤2*H := by
    unfold u
    rw [← ginibreFrameDiagonalDifference_assemble_last x a w,hy]
    exact abs_ginibreFrameDiagonalDifference_le_transfer y i _
  have hJ := (ginibreFrameDiagonalJacobian_log_bounds x (by positivity : 0≤2*H) hD).1
  have hJ' : ginibreFrameDiagonalJacobian x≤Real.exp ((4*(Fintype.card (FlagLowerEntry k):ℝ))*H) := by
    rw [← Real.exp_log (ginibreFrameDiagonalJacobian_pos x)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hJ.trans_eq (by ring)))
  have hRowJ := abs_log_ginibreFrameRowJacobian_le u hU
  have hRowJ' : ginibreFrameRowJacobian u≤Real.exp ((4*(k:ℝ))*H) := by
    rw [← Real.exp_log (ginibreFrameRowJacobian_pos u)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hRowJ.trans_eq (by ring)))
  have hRet := ENNReal.ofReal_le_ofReal (ginibreFrameFrozenRow_cyclic_densityRatio_le hq hδ hBulk hW a x)
  change ENNReal.ofReal R≤ENNReal.ofReal (b^k*(Complex.normSq (ginibreFrameMeanWeight
    (ginibreFrameClosingRowWeight a x)).det)⁻¹) at hRet
  have hR' := ginibreFrameClosingRowJacobian_eq_realRowJacobian a x
  change ENNReal.ofReal ((Complex.normSq (ginibreFrameMeanWeight (ginibreFrameClosingRowWeight a x)).det)⁻¹)=
    ENNReal.ofReal (ginibreFrameRowJacobian u) at hR'
  rw [ENNReal.ofReal_mul (pow_nonneg hb _),hR'] at hRet
  have hRet' := hRet.trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hRowJ'))
  have hD' := ginibreFrameHierarchicalDensity_le_diagonalJacobian hq hδ hBulk hW k l x
  change _≤ENNReal.ofReal (b^ginibreTriangularDimension k*ginibreFrameDiagonalJacobian x) at hD'
  rw [ENNReal.ofReal_mul (pow_nonneg hb _)] at hD'
  refine (mul_le_mul' (hD'.trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hJ')))
    (pow_le_pow_left' hRet' p)).trans_eq ?_
  rw [mul_pow,← ENNReal.ofReal_pow (pow_nonneg hb _),← pow_mul,
    ← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul]
  have hB : ENNReal.ofReal (b^ginibreTriangularDimension k)*ENNReal.ofReal (b^(k*p))=
      ENNReal.ofReal (b^(ginibreTriangularDimension k+k*p)) := by
    rw [pow_add,ENNReal.ofReal_mul (pow_nonneg hb _)]
  have hExp : ENNReal.ofReal (Real.exp ((4*(Fintype.card (FlagLowerEntry k):ℝ))*H))*
      ENNReal.ofReal (Real.exp ((p:ℝ)*((4*(k:ℝ))*H)))=ENNReal.ofReal (Real.exp (t*H)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
    congr 2
    unfold t
    ring
  rw [show ∀ a b c d : ℝ≥0∞,a*b*(c*d)=(a*c)*(b*d) from fun _ _ _ _ ↦ by ac_rfl,hB,hExp]

set_option maxHeartbeats 6000000 in
theorem exists_lintegral_pow_crossoverQuadraticFrameReturn_le
    {δ H : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k p : ℕ) :
    ∃ C : ℝ≥0∞,C≠⊤ ∧ ∀ {l : ℕ} {q W : ℝ} (hq : 0≤q) (hBulk : q≤1-δ) (hW : 0<W), (l+1:ℝ)/W≤H →
      let K := ginibreCyclicComplexRowCovariance l q W
      let hK := (ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk hW l).1
      let μ := (ginibreFrameHierarchicalLaw l q W hK k).withDensity (ginibreFrameHierarchicalDensity l q W k)
      let ρ := ginibreScalarTangentFreeLaw l q W
      let R (x : (Fin l→HermitianMatrixCoordinates k)×(Fin l→ℝ)) :=
        ENNReal.ofReal (ginibreRowConstraintDensityRatio K (ginibreFrameClosingRowWeight x.2 x.1))
      (∫⁻ x,(R x)^p ∂μ.prod ρ)≤C := by
  obtain ⟨A,B,hA,hB,Hexp⟩ := exists_lintegral_exp_ginibreFrameHierarchicalTransfer_le hδ hδ' (k+1)
  let b := 2/min (2/3:ℝ) (2*δ)
  let t := 4*(Fintype.card (FlagLowerEntry k):ℝ)+4*(k:ℝ)*p
  let K₀ := ENNReal.ofReal (b^(ginibreTriangularDimension k+k*p))
  refine ⟨K₀*ENNReal.ofReal (Real.exp (A*t*Real.sqrt H+B*t^2*H)),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,?_⟩
  intro l q W hq hBulk hW hh K hK μ ρ R
  let U := Fin l→HermitianMatrixCoordinates k
  let V := Fin l→HermitianMatrixCoordinates (k+1)
  let S := Fin l→ℝ
  let dPrev := ginibreFrameHierarchicalDensity l q W k
  let μ₀ := ginibreFrameHierarchicalLaw l q W hK k
  let μ₁ := ginibreFrameHierarchicalLaw l q W hK (k+1)
  let e := ginibreFrameRankReadout (k:=k) (n:=l)
  let F (y : V) := dPrev (e y).1*(R ((e y).1,(e y).2.1))^p
  have hR : Measurable R := ((measurable_ginibreFrameConstraintDensityRatio K).comp measurable_swap).ennreal_ofReal
  have hD : Measurable dPrev := measurable_ginibreFrameHierarchicalDensity q W k
  have he : Measurable e := measurable_ginibreFrameRankReadout
  have hF : Measurable F := (hD.comp he.fst).mul ((hR.comp (he.fst.prodMk he.snd.fst)).pow_const _)
  have hM : Measurable (fun x : U ↦ ∫⁻ a : S,(R (x,a))^p ∂ρ) := (hR.pow_const p).lintegral_prod_right'
  have hEq : (∫⁻ y,F y ∂μ₁)=∫⁻ x,(R x)^p ∂μ.prod ρ := by
    rw [lintegral_ginibreFrameHierarchicalLaw_succ q W hK hF,
      lintegral_prod _ (hR.pow_const p).aemeasurable]
    change _=∫⁻ x,(∫⁻ a,(R (x,a))^p ∂ρ) ∂μ₀.withDensity dPrev
    rw [lintegral_withDensity_eq_lintegral_mul _ hD hM]
    change _=∫⁻ x,dPrev x*(∫⁻ a,(R (x,a))^p ∂ρ) ∂μ₀
    apply lintegral_congr
    intro x
    rw [← lintegral_const_mul' _ _ (ginibreFrameHierarchicalDensity_ne_top q W k x)]
    apply lintegral_congr
    intro a
    have h (w : Fin l→Fin k→ℂ) : F (ginibreFrameRankAssemble x a w)=dPrev x*(R (x,a))^p := by
      simp only [F,e,ginibreFrameRankReadout_assemble]
    simp_rw [h,lintegral_const,measure_univ,mul_one]
    rfl
  rw [← hEq]
  let H₁ (y : V) := ENNReal.ofReal (Real.exp (t*ginibreFrameClosedDisjointTransferLog 1 y))
  have hH₁ : Measurable H₁ := (Real.measurable_exp.comp
    ((measurable_ginibreFrameClosedDisjointTransferLog 1).const_mul t)).ennreal_ofReal
  have ht : 0≤t := by unfold t; positivity
  calc
    _ ≤ ∫⁻ y,K₀*H₁ y ∂μ₁ := lintegral_mono (ginibreFrameHierarchicalDensity_mul_return_pow_le hq hδ hBulk hW p)
    _ = K₀*(∫⁻ y,H₁ y ∂μ₁) := lintegral_const_mul _ hH₁
    _ ≤ _ := by
      apply mul_le_mul' le_rfl
      refine (Hexp hq hBulk hW 1 ht).trans ?_
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      simp only [Nat.cast_one,mul_one]
      exact add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hh) (mul_nonneg hA.le ht))
        (mul_le_mul_of_nonneg_left hh (mul_nonneg hB.le (sq_nonneg _)))

end NHBandPoisson
