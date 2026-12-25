module

public import NHBandPoisson.GinibreProductHaarChart
public import NHBandPoisson.GinibreCyclicIncrementInverse

/-! On a fixed neighborhood the cyclic angular transfer is differentiable and injective. -/

@[expose] public noncomputable section

open Matrix NormedSpace Set
open scoped Matrix.Norms.Operator BigOperators

namespace NHBandPoisson

variable {k : ℕ}
local notation "I" => Fin k × Fin k
local notation "M" => Matrix (Fin k) (Fin k) ℂ

private theorem ginibreIncrementRecursionStep_logProduct
    (β₀ β₁ : ℝ) (hβ : β₁≠0) (X Y : M)
    (hExp : ginibreMatrixExponential (Complex.I • ginibreHermitianLogProduct (β₀ • X) (β₁ • Y)) =
      ginibreMatrixExponential (Complex.I • (β₀ • X))*ginibreMatrixExponential (Complex.I • (β₁ • Y)))
    (hId : ginibreHermitianLogProduct 0 (β₁ • Y)=β₁ • Y) :
    ginibreIncrementRecursionStep β₀ β₁ X (ginibreHermitianLogProduct (β₀ • X) (β₁ • Y))=Y := by
  let Z := ginibreHermitianLogProduct (β₀ • X) (β₁ • Y)
  have hCancel :
      ginibreMatrixExponential (Complex.I • ((-β₀) • X))*
        ginibreMatrixExponential (Complex.I • (β₀ • X))=1 := by
    rw [neg_smul,smul_neg,
      ← ginibreMatrixExponential_add_of_commute (Commute.refl _).neg_left,neg_add_cancel,
      ginibreMatrixExponential,exp_zero]
  have hRec : ginibreHermitianLogProduct ((-β₀) • X) Z =
      ginibreHermitianLogProduct 0 (β₁ • Y) := by
    unfold ginibreHermitianLogProduct
    change (-Complex.I) • ginibreMatrixLogNear
      (ginibreMatrixExponential (Complex.I • ((-β₀) • X))*ginibreMatrixExponential (Complex.I • Z)) =
        (-Complex.I) • ginibreMatrixLogNear
      (ginibreMatrixExponential (Complex.I • (0:M))*ginibreMatrixExponential (Complex.I • (β₁ • Y)))
    rw [show ginibreMatrixExponential (Complex.I • Z)=_ from hExp,← Matrix.mul_assoc,
      hCancel,Matrix.one_mul,smul_zero,show ginibreMatrixExponential (0:M)=1 from exp_zero,Matrix.one_mul]
  unfold ginibreIncrementRecursionStep
  rw [hRec,hId,smul_smul,inv_mul_cancel₀ hβ,one_smul]

def ginibreCyclicTransferDomain {J : Type*} [Fintype J] (δ : ℝ) : Set (J × I → ℝ) :=
  {x | ∀ i : J, ‖ginibreCyclicCoordinateMatrix x i‖≤δ}

theorem exists_ginibreCyclicCoordinateTransfer_regular (hk : 0<k) {qMax a : ℝ}
    (hqMax₀ : 0≤qMax) (hqMax₁ : qMax<1) (ha : 0<a) :
    ∃ δ : ℝ, 0<δ ∧ ∀ l : ℕ, ∀ q ∈ Icc (0:ℝ) qMax,
      let prev := (finRotate (l+1)).symm
      let β₀ := ginibreAngularIncrementWeight q
      let β₁ := 1-β₀
      let T := ginibreCyclicCoordinateTransfer (k:=k) prev β₀ β₁
      let s := ginibreCyclicTransferDomain (J:=Fin (l+1)) (k:=k) δ
      InjOn T s ∧ (∀ x ∈ s, DifferentiableAt ℝ T x) ∧
        s ⊆ ginibreProductExponentialBox a ∧ T '' s ⊆ ginibreProductExponentialBox a := by
  obtain ⟨r,s,η,hr,hs,_,hInv⟩ := exists_ginibreCyclicIncrementInverse (k:=k) hqMax₀ hqMax₁
  obtain ⟨B,hB,hWeight⟩ := exists_ginibreAngularIncrementWeight_abs_bound hqMax₀ hqMax₁
  obtain ⟨K,d,hK,hd,hError⟩ := exists_norm_ginibreCyclicIncrementTransfer_sub_linear_le (k:=k) hk hqMax₀ hqMax₁
  obtain ⟨e,he,hExp,hHerm,hId⟩ := exists_ginibreHermitianLogProduct_chart (k:=k)
  obtain ⟨f,hf,hDiff⟩ := exists_ginibreHermitianLogProduct_differentiableAt_real (k:=k)
  let H := 2*(B+K)
  have hB₀ : 0<B := zero_lt_one.trans_le hB
  have hH : 0<H := by dsimp only [H]; positivity
  let δ := min (min r (min d 1)) (min ((min e f)/(2*B)) ((min s a)/(2*(1+H))))
  have hδ : 0<δ := by dsimp only [δ]; positivity
  have hδr : δ≤r := (min_le_left _ _).trans (min_le_left _ _)
  have hδd : δ≤d := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ1 : δ≤1 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδef : B*δ<min e f := by
    have h := (min_le_right _ _ : δ≤_).trans (min_le_left _ _)
    have h' := (le_div_iff₀ (by positivity : 0<2*B)).mp h
    nlinarith only [h',lt_min he hf]
  have hδsa : (1+H)*δ<min s a := by
    have h := (min_le_right _ _ : δ≤_).trans (min_le_right _ _)
    have h' := (le_div_iff₀ (by positivity : 0<2*(1+H))).mp h
    nlinarith only [h',lt_min hs ha]
  have hδs : H*δ<s :=
    (lt_of_le_of_lt (by nlinarith [hδ.le]) hδsa).trans_le (min_le_left _ _)
  have hδa : H*δ<a :=
    (lt_of_le_of_lt (by nlinarith [hδ.le]) hδsa).trans_le (min_le_right _ _)
  have hδa' : δ<a :=
    (lt_of_le_of_lt (by nlinarith only [mul_nonneg hH.le hδ.le]) hδsa).trans_le (min_le_right _ _)
  refine ⟨δ,hδ,fun l q hq ↦ ?_⟩
  let prev := (finRotate (l+1)).symm
  let β₀ := ginibreAngularIncrementWeight q
  let β₁ := 1-β₀
  let T := ginibreCyclicCoordinateTransfer (k:=k) prev β₀ β₁
  let S := ginibreCyclicTransferDomain (J:=Fin (l+1)) (k:=k) δ
  let ξ (x : Fin (l+1) × I → ℝ) := ginibreCyclicCoordinateMatrix x
  let ζ (x : Fin (l+1) × I → ℝ) := ginibreCyclicIncrementTransfer prev β₀ β₁ (ξ x)
  obtain ⟨hβ₀,hβ₁⟩ := hWeight q hq
  have hβ : β₁≠0 := by
    have h := (ginibreAngularIncrementWeight_contracts q hq.1 (hq.2.trans_lt hqMax₁)).1
    change 1/2≤β₁ at h
    linarith
  have hξH (x : Fin (l+1) × I → ℝ) (i : Fin (l+1)) : (ξ x i).IsHermitian := by
    dsimp only [ξ,ginibreCyclicCoordinateMatrix]
    rw [ginibreHermitianCoordinateMap_apply]
    exact isHermitian_ginibreHermitianRealCoordinates _
  have hScale {c : ℝ} (hc : |c|≤B) {X : M} (hX : ‖X‖≤δ) :
      ‖c • X‖ < min e f := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul hc hX (norm_nonneg _) hB₀.le).trans_lt hδef
  have hζH {x} (hx : x ∈ S) (i : Fin (l+1)) : (ζ x i).IsHermitian :=
    hHerm _ _ ((hξH x (prev i)).smul (IsSelfAdjoint.all β₀))
      ((hξH x i).smul (IsSelfAdjoint.all β₁))
      ((hScale hβ₀ (hx (prev i))).trans_le (min_le_left _ _))
      ((hScale hβ₁ (hx i)).trans_le (min_le_left _ _))
  have hζB {x} (hx : x ∈ S) (i : Fin (l+1)) : ‖ζ x i‖≤H*δ := by
    let X := ξ x (prev i)
    let Y := ξ x i
    let W := β₀ • X+β₁ • Y
    have hR : ‖ζ x i-W‖≤K*(‖X‖^2+‖Y‖^2) :=
      hError q hq X Y ((hx _).trans hδd) ((hx _).trans hδd)
    have hW : ‖W‖ ≤ 2*B*δ := by
      refine (norm_add_le _ _).trans ?_
      simp only [norm_smul,Real.norm_eq_abs]
      have h := add_le_add (mul_le_mul hβ₀ (hx (prev i)) (norm_nonneg _) hB₀.le)
        (mul_le_mul hβ₁ (hx i) (norm_nonneg _) hB₀.le)
      exact h.trans_eq (by ring)
    have hh (u : ℝ) (hu₀ : 0≤u) (hu₁ : u≤δ) : u^2≤δ :=
      (pow_le_pow_left₀ hu₀ hu₁ 2).trans (by nlinarith only [mul_nonneg hδ.le (sub_nonneg.mpr hδ1)])
    calc
      _ ≤ ‖ζ x i-W‖+‖W‖ := norm_le_norm_sub_add _ _
      _ ≤ K*(‖X‖^2+‖Y‖^2)+2*B*δ := add_le_add hR hW
      _ ≤ K*(δ+δ)+2*B*δ :=
        add_le_add_left (mul_le_mul_of_nonneg_left
          (add_le_add (hh _ (norm_nonneg _) (hx (prev i))) (hh _ (norm_nonneg _) (hx i))) hK.le) _
      _ = _ := by dsimp only [H]; ring
  have hRec {x} (hx : x ∈ S) (i : Fin (l+1)) :
      ξ x i=ginibreIncrementRecursionStep β₀ β₁ (ξ x (prev i)) (ζ x i) :=
    (ginibreIncrementRecursionStep_logProduct β₀ β₁ hβ _ _
      (hExp _ _ ((hScale hβ₀ (hx _)).trans_le (min_le_left _ _))
        ((hScale hβ₁ (hx _)).trans_le (min_le_left _ _)))
      (hId _ ((hScale hβ₁ (hx _)).trans_le (min_le_left _ _)))).symm
  have hOutput (x : Fin (l+1) × I → ℝ) (i : Fin (l+1)) :
      ginibreAngularCoordinateSlice k i (T x)=ginibreHermitianCoordinateReadout k (ζ x i) := by
    funext j
    rfl
  have hInput (x : Fin (l+1) × I → ℝ) (i : Fin (l+1)) :
      ginibreHermitianCoordinateReadout k (ξ x i)=ginibreAngularCoordinateSlice k i x :=
    ginibreHermitianCoordinateReadout_leftInverse k _
  change InjOn T S ∧ (∀ x ∈ S, DifferentiableAt ℝ T x) ∧
    S ⊆ ginibreProductExponentialBox a ∧ T '' S ⊆ ginibreProductExponentialBox a
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx y hy hxy
    have he : ζ x=ζ y := by
      funext i
      have h := congrArg (ginibreAngularCoordinateSlice k i) hxy
      rw [hOutput,hOutput] at h
      have h' := congrArg (ginibreHermitianCoordinateMap k) h
      simpa only [ginibreHermitianCoordinateMap_readout_of_isHermitian _ (hζH hx i),
        ginibreHermitianCoordinateMap_readout_of_isHermitian _ (hζH hy i)] using h'
    obtain ⟨z,_,_,_,hUnique,_,_⟩ := hInv l q hq.1 hq.2 (ζ x)
      (fun i ↦ ⟨hζH hx i,(hζB hx i).trans hδs.le⟩)
    have hX : ξ x=z := hUnique _ ((pi_norm_le_iff_of_nonneg hr.le).mpr
      (fun i ↦ (hx i).trans hδr)) (hξH x) (hRec hx)
    have hY : ξ y=z := hUnique _ ((pi_norm_le_iff_of_nonneg hr.le).mpr
      (fun i ↦ (hy i).trans hδr)) (hξH y) (he ▸ hRec hy)
    have h : ξ x=ξ y := hX.trans hY.symm
    funext p
    exact congrFun ((hInput x p.1).symm.trans ((congrArg (ginibreHermitianCoordinateReadout k)
      (congrFun h p.1)).trans (hInput y p.1))) p.2
  · intro x hx
    apply (hasFDerivAt_ginibreCyclicCoordinateTransfer prev β₀ β₁ x _).differentiableAt
    intro i
    apply hDiff
    rw [Prod.norm_def]
    exact max_lt ((hScale hβ₀ (hx _)).trans_le (min_le_right _ _))
      ((hScale hβ₁ (hx _)).trans_le (min_le_right _ _))
  · intro x hx i
    rw [Metric.mem_ball,dist_zero_right,← hInput x i]
    exact ((norm_ginibreHermitianCoordinateReadout_le_operator _).trans (hx i)).trans_lt hδa'
  · rintro _ ⟨x,hx,rfl⟩ i
    rw [Metric.mem_ball,dist_zero_right,hOutput]
    exact ((norm_ginibreHermitianCoordinateReadout_le_operator _).trans (hζB hx i)).trans_lt hδa

end NHBandPoisson
