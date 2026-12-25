module

public import NHBandPoisson.CrossoverVolterraDefectLinearReserve
public import NHBandPoisson.CrossoverPositiveDefectTransferCost
public import NHBandPoisson.GinibreResetTransferBounds
public import NHBandPoisson.GinibreFlatAugmentedFlavorNorm
public import NHBandPoisson.CrossoverUnitaryBlockLinearization
public import NHBandPoisson.CrossoverLinearRingResidualCircle

/-! The Volterra comparison can use a clipped triangular transfer chain
even though the actual positive field is closed and the clipped chain
need not close. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator Kronecker

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "X[" k "]" => HermitianMatrixCoordinates (k+1)
local notation "P[" k "]" => F[k] × F[k]

theorem ginibreVolterraSiteTransfer_tensorTransferPrefix {k l : ℕ}
    (g : J[l] → (M[k])ˣ) {a b : J[l]} (hab : a ≤ b) :
    ginibreVolterraSiteTransfer (ginibreTensorTransferPrefix g) b a =
      (ginibreTransferBetweenCuts g a.castSucc b.castSucc).valᴴ ⊗ₖ (1:M[k]) := by
  simp only [ginibreVolterraSiteTransfer,ginibreTensorTransferPrefix,Matrix.inv_kronecker,inv_one,
    Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
    Matrix.one_mul,ginibreTransferPrefix_adjoint_mul_inv_adjoint g hab]

def crossoverPositiveClippedTransfer {k l : ℕ} (x : J[l] → X[k]) (D : Finset J[l]) (i : J[l]) :
    (M[k])ˣ :=
  if i ∈ D then 1 else ginibreFrameTriangularUnit (x i)

def crossoverPositiveDefectEndpoints {l : ℕ} (D : Finset J[l]) : Finset J[l] :=
  Finset.univ.filter (fun q => 0 < q.val ∧ ginibrePreviousSite q ∈ D)

theorem card_crossoverPositiveDefectEndpoints_le {l : ℕ} (D : Finset J[l]) :
    (crossoverPositiveDefectEndpoints D).card ≤ D.card := by
  apply Finset.card_le_card_of_injOn ginibrePreviousSite
  · intro q hq
    exact ((Finset.mem_filter.mp hq).2).2
  · intro a ha b hb h
    have ha₀ := ((Finset.mem_filter.mp ha).2).1
    have hb₀ := ((Finset.mem_filter.mp hb).2).1
    have hv := congrArg Fin.val h
    change a.val-1 = b.val-1 at hv
    exact Fin.ext (by omega)

theorem isUnit_det_ginibreTensorTransferPrefix {k l : ℕ} (g : J[l] → (M[k])ˣ) (i : J[l]) :
    IsUnit (ginibreTensorTransferPrefix g i).det := by
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  exact Matrix.IsUnit.kronecker (ginibreTransferBetweenCuts g 0 i.castSucc).isUnit isUnit_one

theorem ginibreVolterraSiteTransfer_eq_clipped_outside_defectEndpoints {k l : ℕ}
    (x : J[l] → X[k]) (D : Finset J[l]) (q : J[l])
    (hq : q ∉ crossoverPositiveDefectEndpoints D) :
    let g (i : J[l]) := ginibreFrameTriangularUnit (x i)
    let g₀ := crossoverPositiveClippedTransfer x D
    ginibreVolterraSiteTransfer (ginibreTensorTransferPrefix g) q (ginibrePreviousSite q) =
      ginibreVolterraSiteTransfer (ginibreTensorTransferPrefix g₀) q (ginibrePreviousSite q) := by
  intro g g₀
  by_cases hq₀ : 0 < q.val
  · have hprev := ginibrePreviousSite_lt hq₀
    have hv : q.castSucc.val=(ginibrePreviousSite q).castSucc.val+1 := by
      change q.val=q.val-1+1
      omega
    have hn : ginibrePreviousSite q ∉ D := fun h =>
      hq (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq₀,h⟩)
    rw [ginibreVolterraSiteTransfer_tensorTransferPrefix g hprev.le,
      ginibreVolterraSiteTransfer_tensorTransferPrefix g₀ hprev.le,
      ginibreTransferBetweenCuts_oneSite g hv,ginibreTransferBetweenCuts_oneSite g₀ hv]
    have he : g₀ (ginibrePreviousSite q) = g (ginibrePreviousSite q) :=
      ite_eq_right hn
    change (g (ginibrePreviousSite q)).valᴴ ⊗ₖ (1:M[k]) =
      (g₀ (ginibrePreviousSite q)).valᴴ ⊗ₖ (1:M[k])
    rw [he]
  · have he : ginibrePreviousSite q = q := by
      apply Fin.ext
      change q.val-1=q.val
      omega
    rw [he,ginibreVolterraSiteTransfer_tensorTransferPrefix g le_rfl,
      ginibreVolterraSiteTransfer_tensorTransferPrefix g₀ le_rfl,
      ginibreTransferBetweenCuts_self,ginibreTransferBetweenCuts_self]

theorem norm_ginibreVolterraSiteTransfer_positiveDefectEndpoint_le {k l : ℕ}
    (x : J[l] → X[k]) (D : Finset J[l]) (q : J[l])
    (hq : q ∈ crossoverPositiveDefectEndpoints D) :
    let g (i : J[l]) := ginibreFrameTriangularUnit (x i)
    let c := crossoverPositiveDefectSiteCost (x (ginibrePreviousSite q))
    ‖ginibreVolterraSiteTransfer (ginibreTensorTransferPrefix g) q (ginibrePreviousSite q)‖ ≤
      Real.exp ((1+c/schurScalarCoercivityConstant)/2) := by
  intro g c
  have hq₀ := ((Finset.mem_filter.mp hq).2).1
  have hprev := ginibrePreviousSite_lt hq₀
  have hv : q.castSucc.val=(ginibrePreviousSite q).castSucc.val+1 := by
    change q.val=q.val-1+1
    omega
  rw [ginibreVolterraSiteTransfer_tensorTransferPrefix g hprev.le,ginibreTransferBetweenCuts_oneSite g hv]
  change ‖(g (ginibrePreviousSite q)).valᴴ ⊗ₖ (1:M[k])‖ ≤ _
  refine (l2_norm_ginibreKronecker_one_le _).trans ?_
  rw [Matrix.l2_opNorm_conjTranspose]
  exact (ginibreFrameTriangular_norms_le_exp_positiveDefectSiteCost (x (ginibrePreviousSite q))).1

theorem le_prod_crossoverPositiveDefectVolterraScale_sq {k l : ℕ}
    (x : J[l] → X[k]) (D : Finset J[l]) :
    let g (i : J[l]) := ginibreFrameTriangularUnit (x i)
    let T := crossoverPositiveDefectEndpoints D
    let s (i : J[l]) := crossoverVolterraDefectScale (ginibreTensorTransferPrefix g) T i
    let c (i : J[l]) := 1+crossoverPositiveDefectSiteCost (x i)/schurScalarCoercivityConstant
    let v := Fintype.card P[k]
    Real.exp (-(v:ℝ)*(∑ i ∈ D, c i)) ≤ (∏ i : J[l]×P[k], s i.1)^2 := by
  intro g T s c v
  let f (i : J[l]) := Real.exp (-(c i/2))
  have hc (i : J[l]) : 0 ≤ c i := add_nonneg zero_le_one
    (div_nonneg (crossoverPositiveDefectSiteCost_nonneg _) schurScalarCoercivityConstant_pos.le)
  have hf (i : J[l]) : 0 ≤ f i ∧ f i ≤ 1 :=
    ⟨Real.exp_nonneg _,Real.exp_le_one_iff.mpr (by linarith only [hc i])⟩
  have hT : T.image ginibrePreviousSite ⊆ D := by
    intro i hi
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hi
    exact ((Finset.mem_filter.mp hq).2).2
  have hInj : Set.InjOn ginibrePreviousSite (T : Set J[l]) := by
    intro a ha b hb he
    have ha₀ := ((Finset.mem_filter.mp ha).2).1
    have hb₀ := ((Finset.mem_filter.mp hb).2).1
    have h := congrArg Fin.val he
    change a.val-1=b.val-1 at h
    exact Fin.ext (by omega)
  have hpt (q : J[l]) (hq : q∈T) : f (ginibrePreviousSite q) ≤ s q := by
    unfold f s crossoverVolterraDefectScale
    rw [ite_eq_left hq,Real.exp_neg]
    apply inv_anti₀ (zero_lt_one.trans_le (le_max_left _ _))
    apply max_le (Real.one_le_exp (by positivity [hc (ginibrePreviousSite q)]))
    exact norm_ginibreVolterraSiteTransfer_positiveDefectEndpoint_le x D q hq
  have hProd : (∏ i ∈ D,f i) ≤ ∏ q,s q := by
    calc
      _ ≤ ∏ i ∈ T.image ginibrePreviousSite,f i :=
        Finset.prod_le_prod_of_subset_of_le_one₀ hT (fun i _ => (hf i).1) (fun i _ _ => (hf i).2)
      _ = ∏ q ∈ T,f (ginibrePreviousSite q) := Finset.prod_image hInj
      _ ≤ ∏ q ∈ T,s q := Finset.prod_le_prod₀ (fun q _ => (hf _).1) hpt
      _ = ∏ q ∈ Finset.univ.filter (fun q => q ∈ T), s q := by simp
      _ = _ := by
        rw [Finset.prod_filter]
        congr 1
        ext q
        by_cases hq : q ∈ T
        · rw [ite_eq_left hq]
        · simp only [s,crossoverVolterraDefectScale,ite_eq_right hq]
  have hNorm := pow_le_pow_left₀ (Finset.prod_nonneg (fun i _ => (hf i).1)) hProd (v*2)
  rw [Fintype.prod_prod_type]
  simp only [Finset.prod_const,Finset.card_univ,Finset.prod_pow,← pow_mul]
  refine hNorm.trans_eq' ?_
  unfold f
  rw [← Real.exp_sum,← Real.exp_nat_mul]
  congr 1
  simp only [Finset.sum_neg_distrib,div_eq_mul_inv,← Finset.sum_mul,Nat.cast_mul,Nat.cast_ofNat]
  ring

set_option maxHeartbeats 2800000 in
theorem exists_norm_ginibreVolterraSiteTransfer_clipped_le (k : ℕ)
    {β τ : ℝ} (hβ : 0 ≤ β) (hτ : 0 ≤ τ) :
    ∃ B > 0, ∀ {l : ℕ} (x : J[l] → X[k]) (D : Finset J[l]),
      (∀ i ∉ D, ∀ j, |ginibreHermitianTangentComponent (x i) j| ≤ β) →
      let g₀ := crossoverPositiveClippedTransfer x D
      let p := ginibreFrameIntervalTransferLog g₀
      ∀ t ∈ ginibreGreedyIntervalPartition p τ, ∀ {a b : J[l]},
        t.val.1.val ≤ a.val → a ≤ b → b.val ≤ t.val.2.val →
        ‖ginibreVolterraSiteTransfer (ginibreTensorTransferPrefix g₀) b a‖ ≤ B := by
  obtain ⟨M,hM,hSite⟩ := exists_ginibreFrameTriangular_transferSize_le_on_box (k+1) hβ
  let R := (k+1:ℝ)*((k+1:ℝ)*Real.exp τ*M)^2
  have hR : 0 ≤ R := by unfold R; positivity
  refine ⟨(k+1:ℝ)*R,?_,?_⟩
  · unfold R
    positivity
  intro l x D hx g₀ p t ht a b ha hab hb
  have hg (i : J[l]) : ginibreMatrixTransferSize (g₀ i).val ≤ M := by
    unfold g₀ crossoverPositiveClippedTransfer
    split_ifs with hi
    · have hz (j : GinibreHermitianComponent (k+1)) :
          |ginibreHermitianTangentComponent (0:X[k]) j| ≤ β := by
        rw [show ginibreHermitianTangentComponent (0:X[k]) j = 0 from
          (ginibreHermitianTangentComponentLinear j).map_zero]
        simpa only [abs_zero] using hβ
      simpa only [Units.val_one,ginibreFrameTriangular_zero] using hSite 0 hz
    · exact hSite _ (hx i hi)
  let T := (ginibreTransferBetweenCuts g₀ a.castSucc b.castSucc).valᴴ
  have hTransfer : ginibreMatrixTransferSize (ginibreTransferBetweenCuts g₀ a.castSucc b.castSucc).val ≤ R :=
    ginibreGreedyIntervalTransferWithin_le g₀ hτ hM hg ht ha hab hb
  have hEntry (i j : F[k]) : ‖T i j‖ ≤ R :=
    (norm_ginibreTransfer_adjoint_apply_le g₀ a.castSucc b.castSucc i j).trans hTransfer
  have hFrob : ginibreHilbertSchmidtSq T ≤ ((k+1:ℝ)*R)^2 := by
    rw [ginibreHilbertSchmidtSq_eq_sum]
    calc
      _ ≤ ∑ _i : F[k], ∑ _j : F[k], R^2 :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
          pow_le_pow_left₀ (norm_nonneg _) (hEntry i j) 2))
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,
          nsmul_eq_mul,Nat.cast_add,Nat.cast_one]; ring
  rw [ginibreVolterraSiteTransfer_tensorTransferPrefix g₀ hab]
  refine (l2_norm_ginibreKronecker_one_le T).trans
    ((l2_norm_le_sqrt_ginibreHilbertSchmidtSq T).trans ((Real.sqrt_le_sqrt hFrob).trans_eq ?_))
  exact Real.sqrt_sq (by positivity)

theorem card_crossoverVolterraDefectScale_ne_one_le {F : Type*}
    [Fintype F] [DecidableEq F] {l : ℕ} (H : J[l] → Matrix F F ℂ) (T : Finset J[l]) :
    ((Finset.univ : Finset (J[l] × F)).filter
      (fun i => crossoverVolterraDefectScale H T i.1 ≠ 1)).card ≤ T.card*Fintype.card F := by
  let B := T.product (Finset.univ : Finset F)
  have hsub : ((Finset.univ : Finset (J[l] × F)).filter
      (fun i => crossoverVolterraDefectScale H T i.1 ≠ 1)) ⊆ B := by
    intro i hi
    refine Finset.mem_product.mpr ⟨?_,Finset.mem_univ _⟩
    by_contra h
    exact (Finset.mem_filter.mp hi).2 (ite_eq_right h)
  exact (Finset.card_le_card hsub).trans_eq
    ((Finset.card_product T (Finset.univ : Finset F)).trans (by rw [Finset.card_univ]))

end NHBandPoisson
