module

public import NHBandPoisson.GinibreFrameMassNormalization
public import NHBandPoisson.GinibreCycleJacobianStability
public import NHBandPoisson.GaussianProductPowerMoments
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! Global polynomial bounds and local linear bounds for the physical frame height. -/

@[expose] public noncomputable section

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder BigOperators

namespace NHBandPoisson

variable {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
local notation "M" => Matrix J J ℂ

theorem norm_ginibreFrameMassRoot_le (l : ℕ) (H : Fin (l+1) → M)
    (hH : ∀ i, IsUnit (H i)) {b : ℝ} (hb : 0≤b) (h : ∀ i, ‖H i‖≤b) :
    ‖ginibreFrameMassRoot l H‖≤b := by
  rw [ginibreFrameMassRoot,CFC.norm_sqrt _ (ginibreFrameMeanMass_posDef l H hH).posSemidef.nonneg]
  apply (Real.sqrt_le_iff).2 ⟨hb,?_⟩
  apply norm_ginibreCycleMean_le
  intro i
  calc
    _ ≤ ‖H i‖*‖(H i)ᴴ‖ := norm_mul_le _ _
    _ ≤ b^2 := by
      rw [Matrix.l2_opNorm_conjTranspose, ← sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (h i) 2

theorem norm_ginibreFrameMeanMass_sub_one_le (l : ℕ) (H : Fin (l+1) → M)
    {t : ℝ} (ht : 0≤t) (hSmall : t≤1) (h : ∀ i, ‖H i-1‖≤t) :
    ‖ginibreFrameMeanMass l H-1‖≤3*t := by
  rw [ginibreFrameMeanMass,← ginibreCycleMean_const l (1:M),← ginibreCycleMean_sub]
  apply norm_ginibreCycleMean_le
  intro i
  have hAdj : ‖(H i)ᴴ-1‖=‖H i-1‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose (H i-1),Matrix.conjTranspose_sub,Matrix.conjTranspose_one]
  have hN : ‖(H i)ᴴ‖≤1+t := by
    rw [Matrix.l2_opNorm_conjTranspose,show H i=(1:M)+(H i-1) by abel]
    exact (norm_add_le _ _).trans (by rw [norm_one]; gcongr; exact h i)
  rw [show H i*(H i)ᴴ-1=(H i-1)*(H i)ᴴ+((H i)ᴴ-1) by noncomm_ring]
  calc
    _ ≤ ‖H i-1‖*‖(H i)ᴴ‖+‖(H i)ᴴ-1‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) le_rfl)
    _ ≤ t*(1+t)+t := by rw [hAdj]; gcongr <;> exact h i
    _ ≤ _ := by nlinarith [mul_nonneg ht (sub_nonneg.mpr hSmall)]

theorem norm_ginibreFrameMassRoot_sub_one_le (l : ℕ) (H : Fin (l+1) → M)
    (hH : ∀ i, IsUnit (H i)) :
    ‖ginibreFrameMassRoot l H-1‖≤‖ginibreFrameMeanMass l H-1‖ := by
  let A := ginibreFrameMeanMass l H
  let S := ginibreFrameMassRoot l H
  have hA := ginibreFrameMeanMass_posDef l H hH
  have hS : 0≤S := CFC.sqrt_nonneg A
  have hSq : S*S=A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hSum : (1:M)≤S+1 := by simpa only [zero_add] using add_le_add_left hS (1:M)
  have hU : IsUnit (S+1) := CStarAlgebra.isUnit_of_le 1 hSum (by simp)
  let u := hU.unit
  have hu : (u:M)=S+1 := hU.unit_spec
  have hInvPos : 0≤((u⁻¹ : Mˣ):M) := by
    rw [← Ring.inverse_unit, hu, ← Matrix.nonsing_inv_eq_ringInverse]
    have hP : (S+1).PosDef := Matrix.PosDef.posSemidef_add
      (Matrix.nonneg_iff_posSemidef.mp hS) Matrix.PosDef.one
    exact hP.inv.posSemidef.nonneg
  have hUle : (1:Mˣ)≤u := by
    change (1:M)≤(u:M)
    rw [hu]
    exact hSum
  have hInv : ‖((u⁻¹ : Mˣ):M)‖≤1 :=
    (CStarAlgebra.norm_le_one_iff_of_nonneg _ hInvPos).2 (CStarAlgebra.inv_le_one hUle)
  have he : (S-1)*(u:M)=A-1 := by
    rw [hu,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul,hSq]
    abel
  have hh := congrArg (fun B : M ↦ B*((u⁻¹ : Mˣ):M)) he
  change (S-1)*(u:M)*((u⁻¹ : Mˣ):M)=(A-1)*((u⁻¹ : Mˣ):M) at hh
  rw [Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one] at hh
  rw [hh]
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hInv)

theorem norm_ginibreMassNormalizedFrame_sub_one_le (l : ℕ) (H : Fin (l+1) → M)
    (hH : ∀ i, IsUnit (H i)) {t : ℝ} (ht : 0≤t) (hSmall : t≤1/6) (h : ∀ i, ‖H i-1‖≤t)
    (i : Fin (l+1)) : ‖ginibreMassNormalizedFrame l H i-1‖≤8*t := by
  let S := ginibreFrameMassRoot l H
  have hS : ‖S-1‖≤3*t := (norm_ginibreFrameMassRoot_sub_one_le l H hH).trans
    (norm_ginibreFrameMeanMass_sub_one_le l H ht (hSmall.trans (by norm_num)) h)
  have hBound : ‖(1:M)⁻¹‖*‖S-1‖≤1/2 := by rw [inv_one,norm_one,one_mul]; linarith only [hS,hSmall]
  obtain ⟨hD,hInv⟩ := isUnit_det_ginibrePerturbed_and_inverse_le (1:M) S (by simp)
    (show (1/2:ℝ)<1 by norm_num) hBound
  have hInv' : ‖S⁻¹‖≤2 := by norm_num at hInv; exact hInv
  have he : ginibreMassNormalizedFrame l H i-1=S⁻¹*(H i-S) := by
    change S⁻¹*H i-1=S⁻¹*(H i-S)
    rw [Matrix.mul_sub,Matrix.nonsing_inv_mul _ hD]
  have hDiff : ‖H i-S‖≤4*t := by
    rw [show H i-S=(H i-1)-(S-1) by abel]
    exact (norm_sub_le _ _).trans ((add_le_add (h i) hS).trans_eq (by ring))
  rw [he]
  exact (norm_mul_le _ _).trans ((mul_le_mul hInv' hDiff (norm_nonneg _) (by norm_num)).trans_eq (by ring))

theorem norm_det_ginibreMassNormalizedFrame_inverseMean_le (l : ℕ) (H : Fin (l+1) → M)
    (hH : ∀ i, IsUnit (H i)) {b : ℝ} (hb : 0≤b) (h : ∀ i, ‖H i‖≤b) (hInv : ∀ i, ‖(H i)⁻¹‖≤b) :
    ‖(ginibreCycleInverseMassMean l (ginibreMassNormalizedFrame l H)).det‖≤
      ((Fintype.card J).factorial:ℝ)*(b^4)^(Fintype.card J) := by
  let G := ginibreMassNormalizedFrame l H
  let B := ginibreCycleInverseMassMean l G
  have hN (i : Fin (l+1)) : ‖(G i)⁻¹‖≤b^2 := by
    rw [ginibreMassNormalizedFrame_inv l H hH i,sq]
    exact (norm_mul_le _ _).trans (mul_le_mul (hInv i) (norm_ginibreFrameMassRoot_le l H hH hb h)
      (norm_nonneg _) hb)
  have hB : ‖B‖≤b^4 := by
    change ‖ginibreCycleMean l (fun i ↦ (G i*(G i)ᴴ)⁻¹)‖≤b^4
    apply norm_ginibreCycleMean_le
    intro i
    rw [Matrix.mul_inv_rev,← Matrix.conjTranspose_nonsing_inv,Matrix.l2_opNorm_conjTranspose_mul_self]
    calc
      _ ≤ b^2*b^2 := mul_le_mul (hN i) (hN i) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  simpa only [Fintype.card_perm] using norm_det_le_of_entries_le B
    (fun i j ↦ (norm_entry_le_ginibreL2OperatorNorm B i j).trans hB)

end NHBandPoisson
