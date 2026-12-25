module

public import NHBandPoisson.CrossoverArcSpatialPinEnergy
public import NHBandPoisson.CrossoverRankOneSchurConstraint
public import NHBandPoisson.CrossoverRankOneSchurBlockMark

/-! For a block-constant pin, the Gaussian spatial exponent is
determined by the pinned line's block masses and their neighbor averages. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal NNReal ComplexOrder ComplexConjugate

namespace NHBandPoisson

variable {l k m : ℕ}
local notation "R" => Fin 1 ⊕ Fin m
local notation "J" => Fin (l+1)
local notation "U" => ComplexUnitary R
local notation "K" => Matrix (Fin 1) (Fin 1) ℂ
variable (d : (Fin 1 ⊕ Fin m)≃Site (1+k) (l+1))
variable (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d))
local notation "S" => schurFlagReindexedRingSupport d

set_option maxHeartbeats 2100000 in
theorem crossoverArcSchurSpatialPinEnergy_eq_blockSum (hL : 3≤l+1)
    (a : J→ℂ) (u : U)
    (hMass : ∀ i,(schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i).PosDef)
    (hu : ∀ i,(schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding S q)
      (schurFlagUnitaryColumns u) i).det≠0) :
    let s := crossoverRankOneSchurBlockMass d u
    crossoverArcSchurSpatialPinEnergy d q (fun r ↦ a (d r).1) u=
      ∑ i : J,‖a i‖^2*(s i/(3*crossoverRankOneAverageMass s i)) := by
  intro s
  let Q : Matrix R (Fin 1) ℂ := schurFlagUnitaryColumns u
  let c := crossoverRankOneAverageMass s
  let C (r : R) := schurFlagSplitConstraint S q Q r
  have hs (i : J) : 0<s i := crossoverRankOneSchurBlockMass_pos d u hMass i
  have hc (i : J) : 0<c i := crossoverRankOneAverageMass_pos hs i
  have hB (i : J) : schurFlagRingBlockMass d Q i=(s i:ℂ) • (1:K) := by
    have h := (hMass i).det_pos
    rw [Matrix.det_fin_one] at h
    ext p r
    rw [show p=0 from Subsingleton.elim _ _,show r=0 from Subsingleton.elim _ _]
    simp only [Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]
    exact Complex.ext rfl (by simpa only [eq_comm,Complex.ofReal_im] using (Complex.pos_iff.mp h).2)
  have hCov (i : J) : schurFlagRingRawBlockCovariance d Q i=((3*c i:ℝ):ℂ) • (1:K) := by
    rw [schurFlagRingRawBlockCovariance_eq_adjacent_sum,sum_if_adjacent_eq_neighbors hL,Fin.sum_univ_three]
    simp only [cycleNeighbor,hB]
    ext p r
    rw [show p=0 from Subsingleton.elim _ _,show r=0 from Subsingleton.elim _ _]
    simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]
    unfold c crossoverRankOneAverageMass
    push_cast
    ring
  have hRow (i : J) (j : Fin (1+k)) :
      directionLengthSq (gaussianConstraintLift (C (d.symm (i,j))) (a i • Q (d.symm (i,j))))=
        ‖a i‖^2*‖Q (d.symm (i,j)) 0‖^2/(3*c i) := by
    let r := d.symm (i,j)
    let w := (3*c i:ℝ)
    have hG : C r*(C r)ᴴ=(w:ℂ) • (1:K) := by
      have h' := schurFlagRingSplitConstraint_gram_eq d q Q i j
      change C r*(C r)ᴴ=(schurFlagRingRawBlockCovariance d Q i)ᵀ at h'
      rw [h',hCov,Matrix.transpose_smul,Matrix.transpose_one]
    have hInv : ((w:ℂ) • (1:K))⁻¹=((w⁻¹:ℝ):ℂ) • (1:K) := by
      have hw : (w:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (mul_pos (by norm_num) (hc i)).ne'
      let v := Units.mk0 (w:ℂ) hw
      rw [Complex.ofReal_inv]
      change (v • (1:K))⁻¹=v⁻¹ • (1:K)
      simpa only [inv_one] using (Matrix.inv_smul' (1:K) v (by simp))
    rw [directionLengthSq_gaussianConstraintLift _ (schurFlagSplitConstraint_gram_ne_zero S q Q r (hu r)),
      hG,hInv,Matrix.smul_mulVec,Matrix.one_mulVec]
    simp only [dotProduct,Fin.sum_univ_one,Pi.star_apply,Pi.smul_apply,smul_eq_mul]
    let x := a i*Q r 0
    change (star x*(((w⁻¹:ℝ):ℂ)*x)).re=‖a i‖^2*‖Q r 0‖^2/w
    have hProd : star x*(((w⁻¹:ℝ):ℂ)*x)=(x*conj x)*((w⁻¹:ℝ):ℂ) := by
      rw [Complex.star_def]
      ring
    rw [hProd,Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_mul,Complex.ofReal_re]
    simp only [x,norm_mul,mul_pow,div_eq_mul_inv]
  unfold crossoverArcSchurSpatialPinEnergy
  let E (r : R) := directionLengthSq (gaussianConstraintLift (C r) (a (d r).1 • Q r))
  change (∑ r : R,E r)=_
  rw [← d.symm.sum_comp E,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hS : (∑ j : Fin (1+k),‖Q (d.symm (i,j)) 0‖^2)=s i := by
    simp only [s,crossoverRankOneSchurBlockMass_eq_blockMass,blockMass,crossoverRankOneSchurSiteVector,Q]
  have hE (j : Fin (1+k)) : E (d.symm (i,j))=‖a i‖^2*‖Q (d.symm (i,j)) 0‖^2/(3*c i) := by
    simpa only [E,d.apply_symm_apply] using hRow i j
  simp only [hE,div_eq_mul_inv,← Finset.sum_mul,← Finset.mul_sum,hS,c]
  ring

def crossoverArcSpatialBlockPinAction (W : ℕ) (a : J→ℂ) (s : J→ℝ) : ℝ :=
  (W:ℝ)*∑ i : J,‖a i‖^2*(s i/crossoverRankOneAverageMass s i)

theorem crossoverArcSchurSpatialPinDensity_eq_center_mul_blockExp (hL : 3≤l+1)
    (a : J→ℂ) (u : U)
    (hMass : ∀ i,(schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i).PosDef)
    (hu : ∀ i,(schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding S q)
      (schurFlagUnitaryColumns u) i).det≠0) :
    crossoverArcSchurSpatialPinDensity d q (6*(((1+k:ℕ):ℝ≥0)))⁻¹ (fun r ↦ a (d r).1) u=
      crossoverRankOnePinConstraint d q 0 u*
        ENNReal.ofReal (Real.exp (-crossoverArcSpatialBlockPinAction (1+k) a (crossoverRankOneSchurBlockMass d u))) := by
  rw [crossoverArcSchurSpatialPinDensity_eq_center_mul_exp d q _ u hu,
    crossoverArcSchurSpatialPinEnergy_eq_blockSum d q hL a u hMass hu]
  let s := crossoverRankOneSchurBlockMass d u
  let c := crossoverRankOneAverageMass s
  have hRow (i : J) : ‖a i‖^2*(s i/(3*c i))=3⁻¹*(‖a i‖^2*(s i/c i)) := by
    rw [div_mul_eq_div_div_swap,div_eq_mul_inv (s i/c i) 3]
    ring
  change crossoverRankOnePinConstraint d q 0 u *
    ENNReal.ofReal (Real.exp (-(∑ i : J,‖a i‖^2*(s i/(3*c i)))/
      (2*(((6*(((1+k:ℕ):ℝ≥0)))⁻¹:ℝ≥0):ℝ))))=_
  simp only [hRow,← Finset.mul_sum]
  congr 3
  change -(3⁻¹*(∑ i : J,‖a i‖^2*(s i/c i)))/
      (2*(((6*(((1+k:ℕ):ℝ≥0)))⁻¹:ℝ≥0):ℝ))=
    -(((1+k:ℕ):ℝ)*∑ i : J,‖a i‖^2*(s i/c i))
  simp only [NNReal.coe_inv,NNReal.coe_mul,NNReal.coe_natCast]
  norm_num
  have hw : ((1+k:ℕ):ℝ)≠0 := by positivity
  field_simp [hw]
  ring

theorem abs_crossoverArcSpatialBlockPinAction_sub_le
    (W : ℕ) (a : J→ℂ) (s : J→ℝ) (η : ℝ)
    (hη : ∀ i,|s i/crossoverRankOneAverageMass s i-1|≤η) :
    |crossoverArcSpatialBlockPinAction W a s-(W:ℝ)*∑ i : J,‖a i‖^2|≤
      η*((W:ℝ)*∑ i : J,‖a i‖^2) := by
  unfold crossoverArcSpatialBlockPinAction
  rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg W),mul_left_comm η]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg W)
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hSub : ‖a i‖^2*(s i/crossoverRankOneAverageMass s i)-‖a i‖^2=
      ‖a i‖^2*(s i/crossoverRankOneAverageMass s i-1) := by rw [mul_sub,mul_one]
  rw [hSub,abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm η]
  exact mul_le_mul_of_nonneg_left (hη i) (sq_nonneg _)

theorem abs_crossoverArcSpatialBlockPinAction_sub_mean_le
    (W : ℕ) (a : J→ℂ) (ε : ℂ) (s : J→ℝ) {B η : ℝ}
    (hε : (W:ℝ)*(l+1:ℝ)*‖ε‖^2=1) (hB : ∀ i,‖a i‖≤B)
    (hη : ∀ i,|s i/crossoverRankOneAverageMass s i-1|≤η) :
    |crossoverArcSpatialBlockPinAction W (fun i ↦ ε*a i) s-
      (∑ i : J,‖a i‖^2)/(l+1:ℝ)|≤η*B^2 := by
  have hW : (W:ℝ)*‖ε‖^2=(l+1:ℝ)⁻¹ := by
    have hL : (l+1:ℝ)≠0 := by positivity
    rw [← one_div]
    apply (eq_div_iff hL).mpr
    nlinarith only [hε]
  have hMass : (W:ℝ)*∑ i : J,‖ε*a i‖^2=(∑ i : J,‖a i‖^2)/(l+1:ℝ) := by
    simp only [norm_mul,mul_pow,← Finset.mul_sum,← mul_assoc,hW,div_eq_mul_inv]
    exact mul_comm _ _
  have hg := abs_crossoverArcSpatialBlockPinAction_sub_le W (fun i ↦ ε*a i) s η hη
  rw [hMass] at hg
  refine hg.trans (mul_le_mul_of_nonneg_left ?_ ((abs_nonneg _).trans (hη 0)))
  apply (div_le_iff₀ (by positivity : (0:ℝ)<l+1)).mpr
  calc
    (∑ i : J,‖a i‖^2)≤∑ _i : J,B^2 :=
      Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hB i) 2
    _ = B^2*(l+1:ℝ) := by simp [Nat.cast_succ,mul_comm]

theorem abs_crossoverRankOneAverageMass_ratio_sub_one_le_of_logIncrements
    (s : J→ℝ) (hs : ∀ i,0<s i) (δ : ℝ)
    (hb : ∀ i,|logMassIncrements (Real.log ∘ s) i|≤δ) (i : J) :
    |s i/crossoverRankOneAverageMass s i-1|≤Real.exp δ-Real.exp (-δ) := by
  let e := finRotate (l+1)
  let c := crossoverRankOneAverageMass s i
  have hδ : 0≤δ := (abs_nonneg _).trans (hb i)
  have hOneL : Real.exp (-δ)≤1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hδ)
  have hOneU : 1≤Real.exp δ := Real.one_le_exp_iff.mpr hδ
  have hAdj (j k : J) (hjk : |Real.log (s j)-Real.log (s k)|≤δ) :
      Real.exp (-δ)≤s j/s k ∧ s j/s k≤Real.exp δ := by
    rw [← Real.exp_log (hs j),← Real.exp_log (hs k),← Real.exp_sub]
    exact ⟨Real.exp_le_exp.mpr (abs_le.mp hjk).1,Real.exp_le_exp.mpr (abs_le.mp hjk).2⟩
  have hLeft : Real.exp (-δ)≤s (e.symm i)/s i ∧ s (e.symm i)/s i≤Real.exp δ := by
    apply hAdj
    simpa only [logMassIncrements,Function.comp_apply,Equiv.apply_symm_apply,abs_sub_comm,e] using hb (e.symm i)
  have hRight : Real.exp (-δ)≤s (e i)/s i ∧ s (e i)/s i≤Real.exp δ := hAdj _ _ (hb i)
  have hc : 0<c := crossoverRankOneAverageMass_pos hs i
  have hc' : 0<c/s i := div_pos hc (hs i)
  have hEq : c/s i=(s (e.symm i)/s i+1+s (e i)/s i)/3 := by
    unfold c crossoverRankOneAverageMass e
    field_simp [(hs i).ne']
  have hL : Real.exp (-δ)≤c/s i := by rw [hEq]; linarith [hLeft.1,hRight.1]
  have hU : c/s i≤Real.exp δ := by rw [hEq]; linarith [hLeft.2,hRight.2]
  have hInvL : Real.exp (-δ)≤s i/c := by
    rw [Real.exp_neg,← inv_div]
    exact inv_anti₀ hc' hU
  have hInvU : s i/c≤Real.exp δ := by
    rw [← inv_div]
    simpa only [Real.exp_neg,inv_inv] using inv_anti₀ (Real.exp_pos (-δ)) hL
  change |s i/c-1|≤Real.exp δ-Real.exp (-δ)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem abs_crossoverArcSpatialBlockPinAction_sub_mean_le_of_logIncrements
    (W : ℕ) (a : J→ℂ) (ε : ℂ) (s : J→ℝ) (hs : ∀ i,0<s i) {B δ : ℝ}
    (hε : (W:ℝ)*(l+1:ℝ)*‖ε‖^2=1) (hB : ∀ i,‖a i‖≤B)
    (hb : ∀ i,|logMassIncrements (Real.log ∘ s) i|≤δ) :
    |crossoverArcSpatialBlockPinAction W (fun i ↦ ε*a i) s-
      (∑ i : J,‖a i‖^2)/(l+1:ℝ)|≤(Real.exp δ-Real.exp (-δ))*B^2 :=
  abs_crossoverArcSpatialBlockPinAction_sub_mean_le W a ε s hε hB
    (abs_crossoverRankOneAverageMass_ratio_sub_one_le_of_logIncrements s hs δ hb)

end NHBandPoisson
