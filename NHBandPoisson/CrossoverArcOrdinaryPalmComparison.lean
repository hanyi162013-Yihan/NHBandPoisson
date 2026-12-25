module

public import NHBandPoisson.CrossoverArcOrdinaryPinTransport

/-! A partition by the squared diagonal cofactors joins the pin
charts without counting any simple root twice. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Polynomial
open scoped ENNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {W l : ℕ}
local notation "I" => Site W l
local notation "M" => BandMatrix W l

private def crossoverArcChartShare (a : I→ℂ) (i : I) : ℝ≥0∞ :=
  ENNReal.ofReal (‖a i‖^2/(∑ j,‖a j‖^2))

private theorem crossoverArcChartShare_sum (a : I→ℂ) (ha : ∃ i,a i≠0) :
    ∑ i,crossoverArcChartShare a i=1 := by
  obtain ⟨j,hj⟩ := ha
  have hPos : 0<∑ i,‖a i‖^2 :=
    (pow_pos (norm_pos_iff.mpr hj) 2).trans_le
      (Finset.single_le_sum (f:=fun i ↦ ‖a i‖^2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
  unfold crossoverArcChartShare
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ div_nonneg (sq_nonneg _) hPos.le),
    ← Finset.sum_div,div_self hPos.ne',ENNReal.ofReal_one]

private theorem crossoverArcSimpleRootSum_eq_sum_charts (p : ℂ[X])
    (a : ℂ→I→ℂ) (g : ℂ→ℝ≥0∞) (ha : ∀ u : crossoverArcSimpleRoots p,∃ i,a u i≠0) :
    (∑' u : crossoverArcSimpleRoots p,g u)=
      ∑ i,∑' u : crossoverArcSimpleRoots p,
        if a u i≠0 then crossoverArcChartShare (a u) i*g u else 0 := by
  rw [← Summable.tsum_finsetSum (fun _ _ ↦ ENNReal.summable)]
  apply tsum_congr
  intro u
  have he (i : I) : (if a u i≠0 then crossoverArcChartShare (a u) i*g u else 0)=
      crossoverArcChartShare (a u) i*g u := by
    by_cases h : a u i=0 <;> simp [h,crossoverArcChartShare]
  simp only [he,← Finset.sum_mul,crossoverArcChartShare_sum (a u) (ha u),one_mul]

set_option maxHeartbeats 4000000 in
theorem lintegral_crossoverArcRestriction_rootSum_eq_ordinaryPalm
    (hW : 0<W) (U V : Finset I) (hVU : V⊆U) (H η : I→ℂ)
    {ε : ℂ} (hε : ε≠0) (s σ : ℂ) (g : M × ℂ→ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ A,(∑' u : crossoverArcSimpleRoots (crossoverArcRestrictionPencilPolynomial U V A H η ε s σ),
      g (A,u)) ∂matrixLaw W l)=
      ∫⁻ X,(∑' u : crossoverArcSimpleRoots (crossoverArcOrdinaryPencil ε X),
        crossoverArcRestrictionOrdinaryMark U V H η ε s σ g (X,u)) ∂matrixLaw W l := by
  let p (A : M) := crossoverArcRestrictionPencilPolynomial U V A H η ε s σ
  let q (A : M) := crossoverArcOrdinaryPencil ε A
  let a (A : M) (u : ℂ) (i : I) := (principalMinor (crossoverArcRestrictionMatrix U V A H η ε s σ u) i).det
  let b (X : M) (u : ℂ) (i : I) :=
    (principalMinor (crossoverArcRestrictionMatrix Finset.univ Finset.univ X
      (fun _ ↦ 0) (fun _ ↦ 0) ε 0 0 u) i).det
  let K := crossoverArcRestrictionOrdinaryMark U V H η ε s σ g
  let G (i : I) (x : M × ℂ) := crossoverArcChartShare (a x.1 x.2) i*g x
  let L (i : I) (x : M × ℂ) := crossoverArcChartShare (b x.1 x.2) i*K x
  let R (i : I) (A : M) := ∑' u : crossoverArcSimpleRoots (p A),if a A u i≠0 then G i (A,u) else 0
  let S (i : I) (X : M) := ∑' u : crossoverArcSimpleRoots (q X),if b X u i≠0 then L i (X,u) else 0
  have hG (i : I) : Measurable (G i) := by
    have hC := (continuous_crossoverArcRestriction_fixedParameters_rootData U V hVU H η ε s σ).2.2
    have hSquare (j : I) : Measurable (fun x : M × ℂ ↦ ‖a x.1 x.2 j‖^2) :=
      (hC j).norm.measurable.pow_const 2
    have hSum : Measurable (fun x : M × ℂ ↦ ∑ j,‖a x.1 x.2 j‖^2) :=
      Finset.measurable_fun_sum _ (fun j _ ↦ hSquare j)
    exact ((hSquare i).div hSum).ennreal_ofReal.mul hg
  have hR (i : I) : Measurable (R i) := measurable_crossoverArcRestriction_pinChartSum
    U V hVU H η ε s σ i (G i) (hG i)
  have hMark (i : I) (x : M × ℂ) :
      crossoverArcRestrictionOrdinaryMark U V H η ε s σ (G i) x=L i x := by
    let δ := crossoverArcOrdinaryPinOffset U V H η ε s σ x.2
    let A := x.1-Matrix.diagonal δ
    have hX : crossoverArcOrdinaryPinMatrix U V A H η ε s σ x.2=x.1 := by
      unfold crossoverArcOrdinaryPinMatrix A
      exact sub_add_cancel _ _
    have hMat := crossoverArcOrdinaryPin_pencilMatrix_eq U V A H η ε s σ x.2
    rw [hX] at hMat
    have hA (j : I) : a A x.2 j=b x.1 x.2 j :=
      congrArg (fun Y : M ↦ (principalMinor Y j).det) hMat.symm
    have hShare : crossoverArcChartShare (a A x.2) i=crossoverArcChartShare (b x.1 x.2) i :=
      congrArg (fun f ↦ crossoverArcChartShare f i) (funext hA)
    unfold L K crossoverArcRestrictionOrdinaryMark G
    change crossoverArcOrdinaryPinLikelihood δ x.1*
      (ENNReal.ofReal (‖(p A).derivative.eval x.2/(q x.1).derivative.eval x.2‖^2)*
        (crossoverArcChartShare (a A x.2) i*g (A,x.2)))=crossoverArcChartShare (b x.1 x.2) i*
      (crossoverArcOrdinaryPinLikelihood δ x.1*
        (ENNReal.ofReal (‖(p A).derivative.eval x.2/(q x.1).derivative.eval x.2‖^2)*g (A,x.2)))
    rw [hShare]
    ac_rfl
  have hL (i : I) : Measurable (L i) := by
    rw [show L i=crossoverArcRestrictionOrdinaryMark U V H η ε s σ (G i) from (funext (hMark i)).symm]
    exact measurable_crossoverArcRestrictionOrdinaryMark U V hVU H η ε s σ (hG i)
  have hS (i : I) : Measurable (S i) := measurable_crossoverArcRestriction_pinChartSum
    Finset.univ Finset.univ (Finset.Subset.refl _) (fun _ : I ↦ 0) (fun _ : I ↦ 0) ε 0 0 i (L i) (hL i)
  have hpChart (A : M) : (∑' u : crossoverArcSimpleRoots (p A),g (A,u))=∑ i,R i A :=
    crossoverArcSimpleRootSum_eq_sum_charts (p A) (a A) (fun u ↦ g (A,u)) (fun u ↦ by
      obtain ⟨i,hi,_⟩ := exists_max_crossoverArcRestriction_diagonalCofactor
        U V hVU A H η ε s σ u u.property.2
      exact ⟨i,hi⟩)
  have hqChart (X : M) : (∑' u : crossoverArcSimpleRoots (q X),K (X,u))=∑ i,S i X :=
    crossoverArcSimpleRootSum_eq_sum_charts (q X) (b X) (fun u ↦ K (X,u)) (fun u ↦ by
      obtain ⟨i,hi,_⟩ := exists_max_crossoverArcRestriction_diagonalCofactor
        Finset.univ Finset.univ (Finset.Subset.refl _) X (fun _ : I ↦ 0) (fun _ : I ↦ 0) ε 0 0 u u.property.2
      exact ⟨i,hi⟩)
  have hEach (i : I) : (∫⁻ A,R i A ∂matrixLaw W l)=∫⁻ X,S i X ∂matrixLaw W l := by
    have h := lintegral_crossoverArcRestriction_pinChart_eq_ordinary hW U V hVU H η hε s σ i (G i) (hG i)
    dsimp only at h
    refine h.trans ?_
    apply lintegral_congr
    intro X
    apply tsum_congr
    intro u
    rw [hMark]
  calc
    _ = ∫⁻ A,∑ i,R i A ∂matrixLaw W l := lintegral_congr hpChart
    _ = ∑ i,∫⁻ A,R i A ∂matrixLaw W l := lintegral_finsetSum _ fun i _ ↦ hR i
    _ = ∑ i,∫⁻ X,S i X ∂matrixLaw W l := Finset.sum_congr rfl (fun i _ ↦ hEach i)
    _ = ∫⁻ X,∑ i,S i X ∂matrixLaw W l := (lintegral_finsetSum _ fun i _ ↦ hS i).symm
    _ = _ := lintegral_congr (fun X ↦ (hqChart X).symm)

end NHBandPoisson
