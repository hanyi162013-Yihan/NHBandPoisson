module

public import NHBandPoisson.CrossoverArcCompanionClippedBase
public import NHBandPoisson.CrossoverArcCompanionDefectGrades

/-! Factorial source grades and a determinant bound for the physical spatial
companion, with arbitrary unresolved radial entries at the damaged sites. -/

@[expose] public noncomputable section

open Matrix Polynomial
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)

def crossoverArcDefectCutEnergy (D : Finset J) (b y : J → ℝ) (t : ℝ) : ℝ :=
  (∑ i∈D, |b i|) + (∑ i, (crossoverCutScalarIncrements D b i)^2) +
    (∑ i, (crossoverCutScalarIncrements D y i)^2) + ((l+1:ℕ):ℝ)*t

def crossoverArcMixedCompanionPolynomial (D : Finset J) (x : Fin l → ℝ) (y : J → ℝ)
    (g a : J → ℂ) (w : ℂ) (m R : J → ℂ) : ℂ[X] :=
  let b := Fin.snoc (α:=fun _ ↦ ℝ) x (-∑ i, x i)
  let M := crossoverArcDefectRadialField D m R
  crossoverArcCenteredCompanionFlatSourcePolynomial x y g a (fun i ↦ w*g i)
    (ginibreFlatAugmentedSiteEdge (l+1) 0).det (crossoverRankOneRegularSiteEdge b y M 0)

theorem eval_one_crossoverArcMixedCompanionPolynomial (D : Finset J) (x : Fin l → ℝ) (y : J → ℝ)
    (g a : J → ℂ) (w : ℂ) (m R : J → ℂ) :
    let b := Fin.snoc (α:=fun _ ↦ ℝ) x (-∑ i, x i)
    let M := crossoverArcDefectRadialField D m R
    (crossoverArcMixedCompanionPolynomial D x y g a w m R).eval 1 =
      ((crossoverRankOnePhysicalReciprocalJacobian b:ℂ)/(ginibreFlatAugmentedSiteEdge (l+1) 0).det)*
        (crossoverArcCenteredCompanionMatrix b y a g w M).det :=
  eval_one_crossoverArcCenteredCompanionFlatSourcePolynomial _ _ _ _ _ _ _

theorem exists_norm_coeff_crossoverArcMixedCompanionPolynomial_le :
    ∃ η A C K H : ℝ, 0 < η ∧ 0 < A ∧ 0 < C ∧ 0 < K ∧ 0 < H ∧
      ∀ l : ℕ, 3 ≤ l+1 → ∀ (D : Finset (Fin (l+1))) (x : Fin l → ℝ) (y : Fin (l+1) → ℝ)
        (g a : Fin (l+1) → ℂ) (w : ℂ) (m R : Fin (l+1) → ℂ) (t B : ℝ),
      let b := Fin.snoc (α:=fun _ ↦ ℝ) x (-∑ i, x i)
      let L := ((l+1:ℕ):ℝ)
      0 ≤ t → t ≤ η → (∀ i ∉ D, |b i| ≤ η ∧ |y i| ≤ η) →
      (∀ i ∉ crossoverRankOneRadialDefectSites D, ‖m i - 1‖ ≤ t) →
      (∀ i, ‖g i‖ ≤ 1) → (∀ i, ‖a i‖ ≤ B) → ∀ p : ℕ,
      ‖(crossoverArcMixedCompanionPolynomial D x y g a w m R).coeff p‖ ≤
        A*(H*L)^(6*D.card)*Real.exp (C*crossoverArcDefectCutEnergy D b y t +
          3*ginibreScalarDiagonalIntervalSupport 1 x + ginibreScalarDiagonalIntervalSupport p x +
          4*(∑ i∈D, |b i|))*
        ((K*L*(‖w‖+4*B))^p/(p.factorial:ℝ))*
        (∏ i∈crossoverRankOneRadialDefectSites D, (1+‖R i‖))^2 := by
  obtain ⟨η,C,K,hη,hC,hK,hbase⟩ := exists_crossoverArcSpatialCutBase_bounds
  obtain ⟨A,hA,hgrade⟩ := exists_norm_coeff_crossoverArcCenteredCompanionFlatSourcePolynomial_defects_le hK
  let H := 2*(1+4*K)*((1+240*Real.sqrt 6)*Real.exp (2*η))
  refine ⟨η,A,C,8*K,H,hη,hA,hC,by positivity,by unfold H; positivity,?_⟩
  intro l hl D x y g a w m R t B b L ht htη hsize hm hg ha p
  have hb : (∑ i, b i) = 0 := by unfold b; rw [Fin.sum_univ_castSucc]; simp
  let b₀ := crossoverCutScalarIncrements D b
  let y₀ := crossoverCutScalarIncrements D y
  let U := crossoverRankOneRegularSiteEdge b₀ y₀ (crossoverArcDefectRadialField D m 1) 0
  let V := crossoverRankOneRegularSiteEdge b y (crossoverArcDefectRadialField D m R) 0
  let F := (crossoverAugmentedDefectRows 1 D).map (crossoverRankOneSiteEdgeEquiv l).symm.toEmbedding
  let Γ := C*crossoverArcDefectCutEnergy D b y t
  obtain ⟨hU,hrow,hcol,hratio⟩ := hbase l hl D b y m t hb ht htη hsize hm
  obtain ⟨hsupp,hcost⟩ := crossoverArcSpatialDefect_rows_and_radius D 0 b y m R
    (by simp) hη.le hK (fun i hi ↦ (hsize i hi).1)
  have hmark (i : Fin (l+1)) : ‖w*g i‖ ≤ ‖w‖ := by
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hg i)
  let d₀ := (ginibreFlatAugmentedSiteEdge (l+1) 0).det
  have h := hgrade l p hl x y g a (fun i ↦ w*g i) d₀ U (V-U) F hg ha hmark hU hrow hcol hsupp Γ hratio
  rw [add_sub_cancel] at h
  let G := Γ + 3*ginibreScalarDiagonalIntervalSupport 1 x + ginibreScalarDiagonalIntervalSupport p x
  let T := ((8*K)*L*(‖w‖+4*B))^p/(p.factorial:ℝ)
  let d := 4*(∑ i∈D, |b i|)
  let Q := (∏ i∈crossoverRankOneRadialDefectSites D, (1+‖R i‖))^2
  let Z := ∏ i∈F, (1+(crossoverDefectRowRadius K F (V-U) i)⁻¹)
  have hB : 0 ≤ B := (norm_nonneg _).trans (ha 0)
  have hc : 2^F.card*Z ≤ (H*L)^(6*D.card)*Real.exp d*Q := hcost
  refine h.trans ?_
  change A*2^F.card*Real.exp G*T*Z ≤ A*(H*L)^(6*D.card)*Real.exp (G+d)*T*Q
  rw [Real.exp_add G d]
  calc
    _ = (A*Real.exp G*T)*(2^F.card*Z) := by ring
    _ ≤ (A*Real.exp G*T)*((H*L)^(6*D.card)*Real.exp d*Q) :=
      mul_le_mul_of_nonneg_left hc (by unfold T L; positivity)
    _ = _ := by ring

/-- Summing the factorial majorant evaluates the normalized physical determinant
at the full spatial source. -/
theorem exists_norm_det_crossoverArcMixedCompanion_le :
    ∃ η A C K H : ℝ, 0 < η ∧ 0 < A ∧ 0 < C ∧ 0 < K ∧ 0 < H ∧
      ∀ l : ℕ, 3 ≤ l+1 → ∀ (D : Finset (Fin (l+1))) (x : Fin l → ℝ) (y : Fin (l+1) → ℝ)
        (g a : Fin (l+1) → ℂ) (w : ℂ) (m R : Fin (l+1) → ℂ) (t B : ℝ),
      let b := Fin.snoc (α:=fun _ ↦ ℝ) x (-∑ i, x i)
      let L := ((l+1:ℕ):ℝ)
      0 ≤ t → t ≤ η → (∀ i ∉ D, |b i| ≤ η ∧ |y i| ≤ η) →
      (∀ i ∉ crossoverRankOneRadialDefectSites D, ‖m i - 1‖ ≤ t) →
      (∀ i, ‖g i‖ ≤ 1) → (∀ i, ‖a i‖ ≤ B) →
      ‖((crossoverRankOnePhysicalReciprocalJacobian b:ℂ)/(ginibreFlatAugmentedSiteEdge (l+1) 0).det)*
        (crossoverArcCenteredCompanionMatrix b y a g w (crossoverArcDefectRadialField D m R)).det‖ ≤
        A*(H*L)^(6*D.card)*Real.exp (C*crossoverArcDefectCutEnergy D b y t +
          4*(∑ i, |b i|) + 4*(∑ i∈D, |b i|) + K*L*(‖w‖+4*B))*
        (∏ i∈crossoverRankOneRadialDefectSites D, (1+‖R i‖))^2 := by
  obtain ⟨η,A,C,K,H,hη,hA,hC,hK,hH,hcoeff⟩ := exists_norm_coeff_crossoverArcMixedCompanionPolynomial_le
  refine ⟨η,A,C,K,H,hη,hA,hC,hK,hH,?_⟩
  intro l hl D x y g a w m R t B b L ht htη hsize hm hg ha
  let P := crossoverArcMixedCompanionPolynomial D x y g a w m R
  let Z := C*crossoverArcDefectCutEnergy D b y t + 4*(∑ i, |b i|) + 4*(∑ i∈D, |b i|)
  let Q := (∏ i∈crossoverRankOneRadialDefectSites D, (1+‖R i‖))^2
  let T := K*L*(‖w‖+4*B)
  let U := A*(H*L)^(6*D.card)*Real.exp Z
  have hB : 0 ≤ B := (norm_nonneg _).trans (ha 0)
  have hU : 0 ≤ U := by unfold U L; positivity
  have hT : 0 ≤ T := by unfold T L; positivity
  have hQ : 0 ≤ Q := sq_nonneg _
  have hc (p : ℕ) : ‖P.coeff p‖ ≤ (U*Q)*(T^p/(p.factorial:ℝ)) := by
    refine (hcoeff l hl D x y g a w m R t B ht htη hsize hm hg ha p).trans ?_
    have he : C*crossoverArcDefectCutEnergy D b y t + 3*ginibreScalarDiagonalIntervalSupport 1 x +
        ginibreScalarDiagonalIntervalSupport p x + 4*(∑ i∈D, |b i|) ≤ Z := by
      unfold Z
      linarith only [ginibreScalarDiagonalIntervalSupport_le_sum_abs 1 x,
        ginibreScalarDiagonalIntervalSupport_le_sum_abs p x]
    calc
      _ ≤ U*(T^p/(p.factorial:ℝ))*Q := by unfold U; gcongr
      _ = _ := by ring
  have h := norm_polynomial_eval_one_le_exp P (le_refl _) (mul_nonneg hU hQ) hT (fun p _ ↦ hc p)
  change ‖(crossoverArcMixedCompanionPolynomial D x y g a w m R).eval 1‖ ≤ _ at h
  rw [eval_one_crossoverArcMixedCompanionPolynomial] at h
  refine h.trans_eq ?_
  change (U*Q)*Real.exp T = A*(H*L)^(6*D.card)*Real.exp (Z+T)*Q
  rw [Real.exp_add]
  unfold U
  ring

end NHBandPoisson
