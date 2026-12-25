module

public import NHBandPoisson.GinibreOrdinaryAngularConjugation
public import NHBandPoisson.GinibreCyclicChartClosure
public import NHBandPoisson.GinibreCyclicHeatChartCover
public import NHBandPoisson.GinibreComplexAngularMultiplier
public import NHBandPoisson.GinibreNormalizedBridge

/-! The unmarked complex angular chart integral is real by simultaneous
entrywise conjugation of the original Haar increments. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped BigOperators Matrix.Norms.Operator

namespace NHBandPoisson

local notation "G[" j "]" => ComplexUnitary (Fin j)
local notation "H[" j "]" => complexUnitaryHaar (Fin j)
local notation "M[" j "]" => Matrix (Fin j) (Fin j) ℂ
local notation "V[" k "," l "]" => (Fin (l+1) × (Fin k × Fin k) → ℝ)

theorem isHermitian_neg_ginibreMatrixEntryConj {k : ℕ} (X : M[k]) (hX : X.IsHermitian) :
    (-ginibreMatrixEntryConj k X).IsHermitian := by
  change (-ginibreMatrixEntryConj k X)ᴴ = -ginibreMatrixEntryConj k X
  rw [Matrix.conjTranspose_neg,← ginibreMatrixEntryConj_conjTranspose,hX.eq]

theorem ginibreAngularFractionalStep_entryConj {k : ℕ} (t : ℝ) (X : M[k]) (hX : X.IsHermitian) :
    ginibreAngularFractionalStep t (-ginibreMatrixEntryConj k X) (isHermitian_neg_ginibreMatrixEntryConj X hX)=
      ginibreUnitaryEntryConj k (ginibreAngularFractionalStep t X hX) := by
  apply Subtype.ext
  change ginibreMatrixExponential (Complex.I • (t • (-ginibreMatrixEntryConj k X)))=
    ginibreMatrixEntryConj k (ginibreMatrixExponential (Complex.I • (t • X)))
  rw [smul_neg,← ginibreMatrixEntryConj_real_smul,ginibreMatrixEntryConj_exp_imaginary]

theorem ginibreClosedIncrements_entryConj (k l : ℕ) (x : Fin l → G[k]) :
    ginibreClosedIncrements (ginibreUnitaryEntryConj k ∘ x)=
      ginibreUnitaryEntryConj k ∘ ginibreClosedIncrements x := by
  funext i
  induction i using Fin.lastCases with
  | last =>
    simp only [ginibreClosedIncrements,Fin.snoc_last,Function.comp_apply]
    rw [(ginibreUnitaryEntryConj k).map_inv]
    unfold ginibreOrderedFinProduct
    rw [map_list_prod,List.map_ofFn]
  | cast j => simp only [ginibreClosedIncrements,Fin.snoc_castSucc,Function.comp_apply]

theorem ginibreAngularHeatCutoff_entryConj {k : ℕ} {I : Type*} [Fintype I]
    (ε : ℝ) (v : I → G[k]) :
    ginibreAngularHeatCutoff ε (ginibreUnitaryEntryConj k ∘ v)=ginibreAngularHeatCutoff ε v := by
  unfold ginibreAngularHeatCutoff ginibreAngularStepCutoff
  simp only [Function.comp_apply,ginibreAngularStepEnergy_entryConj]

set_option maxHeartbeats 7500000 in
theorem exists_ginibreClosedAngularCutoffIntegral_im_eq_zero (k : ℕ)
    {qMax : ℝ} (hq₀ : 0≤qMax) (hq₁ : qMax<1) :
    ∃ R : ℝ, 0<R ∧ ∀ l : ℕ, ∀ q ∈ Icc (0:ℝ) qMax, ∀ r : ℝ, r≤R →
      let p := (finRotate (l+1)).symm
      let β₀ := ginibreAngularIncrementWeight q
      let β₁ := 1-β₀
      let T := ginibreCyclicCoordinateTransfer (k:=k) p β₀ β₁
      let E := @ginibreProductExponential k (Fin (l+1)) _
      let S := ginibreCyclicTransferDomain (k:=k) (J:=Fin (l+1)) r
      ∀ W : ℕ, k≤W → ∀ ε : ℝ,
      ∀ F : (Fin (l+1) → G[k]) → ℂ, Continuous F → F.support⊆E '' S →
      (∀ x∈S, F (E x)=(ginibreAngularHeatCutoff ε (E (T x)):ℂ)*
        Complex.exp (ginibreCyclicOrdinaryAngularAction p W q (ginibreCyclicCoordinateMatrix x))) →
      (∫ x : Fin l → G[k], F (ginibreClosedIncrements x) ∂Measure.pi (fun _ : Fin l ↦ H[k])).im=0 := by
  obtain ⟨r₁,hr₁,hFrac⟩ := exists_ginibreCyclicCoordinateTransfer_fractional k hq₀ hq₁
  obtain ⟨r₂,hr₂,hExp⟩ := exists_exp_ginibreCyclicOrdinaryAngularAction_entryConj k
  let R := min r₁ r₂
  refine ⟨R,lt_min hr₁ hr₂,?_⟩
  intro l q hq r hr p β₀ β₁ T E S W hW ε F hF hSupp hOn
  let Q := ginibreUnitaryEntryConj k
  let c := @ginibreClosedIncrements (G[k]) _ l
  let X (x : V[k,l]) := ginibreCyclicCoordinateMatrix x
  let Y (x : V[k,l]) (i : Fin (l+1)) := -ginibreMatrixEntryConj k (X x i)
  let C (x : V[k,l]) := ginibreCyclicCoordinateEncode (Y x)
  have hX (x : V[k,l]) (i : Fin (l+1)) : (X x i).IsHermitian := by
    unfold X ginibreCyclicCoordinateMatrix
    rw [ginibreHermitianCoordinateMap_apply]
    exact isHermitian_ginibreHermitianRealCoordinates _
  have hY (x : V[k,l]) (i : Fin (l+1)) : (Y x i).IsHermitian :=
    isHermitian_neg_ginibreMatrixEntryConj _ (hX x i)
  have hCY (x : V[k,l]) (i : Fin (l+1)) : X (C x) i=Y x i :=
    ginibreCyclicCoordinateMatrix_encode _ (hY x) i
  have hCS (x : V[k,l]) (hx : x∈S) : C x∈S := by
    intro i
    change ‖X (C x) i‖≤r
    rw [hCY]
    simpa only [Y,norm_neg,norm_ginibreMatrixEntryConj] using hx i
  have hEC (x : V[k,l]) : E (C x)=Q ∘ E x := by
    apply ginibreProductExponential_encode_of_exp (Y x) (hY x)
    intro i
    change ginibreMatrixEntryConj k (ginibreMatrixExponential (Complex.I • X x i))=
      ginibreMatrixExponential (Complex.I • Y x i)
    exact (ginibreMatrixEntryConj_exp_imaginary _).symm
  have hET (x : V[k,l]) (hx : x∈S) : E (T (C x))=Q ∘ E (T x) := by
    have h₁ (y : V[k,l]) (hy : y∈S) :
        E (T y)=fun i ↦ ginibreAngularFractionalStep β₀ (X y (p i)) (hX y (p i))*
          ginibreAngularFractionalStep β₁ (X y i) (hX y i) :=
      hFrac l q hq y (fun i ↦ (hy i).trans (hr.trans (min_le_left _ _))) (hX y)
    rw [h₁ (C x) (hCS x hx),h₁ x hx]
    funext i
    rw [Function.comp_apply,map_mul]
    have hu (t : ℝ) (j : Fin (l+1)) :
        ginibreAngularFractionalStep t (X (C x) j) (hX (C x) j)=
          Q (ginibreAngularFractionalStep t (X x j) (hX x j)) := by
      have hz := ginibreAngularFractionalStep_entryConj t (X x j) (hX x j)
      apply Subtype.ext
      change ginibreMatrixExponential (Complex.I • (t • X (C x) j))=_
      rw [hCY]
      exact congrArg Subtype.val hz
    rw [hu,hu]
  have hInv (u : G[k]) : Q (Q u)=u :=
    Subtype.ext (ginibreMatrixEntryConj_involutive u.val)
  have hconj (v : Fin (l+1) → G[k]) : F (Q ∘ v)=star (F v) := by
    by_cases hv : v∈E '' S
    · obtain ⟨x,hx,rfl⟩ := hv
      rw [← hEC,hOn (C x) (hCS x hx),hOn x hx,hET x hx,ginibreAngularHeatCutoff_entryConj]
      have he : Complex.exp (ginibreCyclicOrdinaryAngularAction p W q (Y x))=
          star (Complex.exp (ginibreCyclicOrdinaryAngularAction p W q (ginibreCyclicCoordinateMatrix x))) :=
        hExp p W hW q (X x) (fun i ↦ (hx i).trans (hr.trans (min_le_right _ _)))
      have hc : ginibreCyclicCoordinateMatrix (C x)=Y x := funext (hCY x)
      rw [hc,he,star_mul]
      simp [mul_comm]
    · have hv' : Q ∘ v∉E '' S := by
        rintro ⟨x,hx,he⟩
        have hz : E (C x)=v := by
          rw [hEC,he]
          exact funext (fun i ↦ hInv (v i))
        exact hv ⟨C x,hCS x hx,hz⟩
      rw [Function.support_subset_iff'.mp hSupp _ hv',
        Function.support_subset_iff'.mp hSupp _ hv,star_zero]
  let μ := Measure.pi (fun _ : Fin l ↦ H[k])
  have hMP : MeasurePreserving (fun x : Fin l → G[k] ↦ Q ∘ x) μ μ :=
    measurePreserving_pi _ _ (fun _ ↦ measurePreserving_ginibreUnitaryEntryConj)
  have hfI : Integrable (F ∘ c) μ := by
    obtain ⟨B,hBound⟩ := (isCompact_univ : IsCompact (univ : Set (Fin (l+1) → G[k]))).exists_bound_of_continuousOn
      hF.continuousOn
    exact (integrable_const B).mono'
      (hF.measurable.comp (measurable_ginibreClosedIncrements (G:=G[k]) l)).aestronglyMeasurable
      (ae_of_all _ (fun x ↦ hBound (c x) trivial))
  exact ginibreComplexAngularMultiplier_mean_reality hMP hfI (fun x ↦ by
    rw [ginibreClosedIncrements_entryConj]
    exact hconj _)

end NHBandPoisson
