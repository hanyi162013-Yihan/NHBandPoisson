module

public import NHBandPoisson.GinibreFlatShiftedTrace
public import NHBandPoisson.CrossoverRankOneFlatInverseLimit
public import NHBandPoisson.CrossoverRankOneRegularTraceLagDecay

/-! Each pair of shifted local block perturbations in the extensive
trace-log has an exact cyclic lag coefficient, including mixed pairs. -/

@[expose] public noncomputable section

open Filter Matrix
open scoped Kronecker Topology Fin.IntCast Fin.NatCast Fin.CommRing

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "S" => J⊕J

def crossoverFlatBlockQuadraticLagCoefficient (a : ℂ)
    (s t u v : Bool) (d e h : J) : ℂ :=
  let G := (ginibreFlatAugmentedSiteEdge (l+1) a)⁻¹
  G (ginibreSiteEdgeLabel v (h+e)) (ginibreSiteEdgeLabel s 0)*
    G (ginibreSiteEdgeLabel t (d-h)) (ginibreSiteEdgeLabel u 0)

set_option maxHeartbeats 8500000 in
theorem trace_ginibreFlatInverse_shiftedBlock_pair {F : Type*} [Fintype F] [DecidableEq F]
    (a : ℂ) (hA : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) a).det)
    (s t u v : Bool) (d e : J) (X Y : J→Matrix F F ℂ) :
    let C := ginibreFlatAugmentedSiteEdge (l+1) a ⊗ₖ (1:Matrix F F ℂ)
    ((C⁻¹*ginibreShiftedBlockPerturbation s t d X)*
      (C⁻¹*ginibreShiftedBlockPerturbation u v e Y)).trace=
      ∑ h : J,crossoverFlatBlockQuadraticLagCoefficient a s t u v d e h*
        ∑ i : J,(X i*Y (i+h)).trace := by
  intro C
  let G := ginibreFlatAugmentedSiteEdge (l+1) a
  let A (i : J) : Matrix S S ℂ := Matrix.single (ginibreSiteEdgeLabel s i) (ginibreSiteEdgeLabel t (i+d)) 1
  let B (j : J) : Matrix S S ℂ := Matrix.single (ginibreSiteEdgeLabel u j) (ginibreSiteEdgeLabel v (j+e)) 1
  have hInv : C⁻¹=G⁻¹ ⊗ₖ (1:Matrix F F ℂ) := (ginibreKronecker_one_det_inv G hA).2
  have hEntry (i j : J) :
      ((G⁻¹*A i)*(G⁻¹*B j)).trace=
        G⁻¹ (ginibreSiteEdgeLabel v (j+e)) (ginibreSiteEdgeLabel s i)*
          G⁻¹ (ginibreSiteEdgeLabel t (i+d)) (ginibreSiteEdgeLabel u j) := by
    unfold B
    rw [← Matrix.mul_assoc,Matrix.trace_mul_single]
    simp only [show MulOpposite.op (1:ℂ)=(1:ℂᵐᵒᵖ) from rfl,one_smul]
    unfold A
    rw [Matrix.mul_apply,Finset.sum_eq_single (ginibreSiteEdgeLabel t (i+d)),
      Matrix.mul_single_apply_same,mul_one]
    · intro p _ hp
      rw [Matrix.mul_single_apply_of_ne 1 _ _ _ _ hp _,zero_mul]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  have hTerm (i h : J) :
      ((G⁻¹*A i)*(G⁻¹*B (i+h))).trace=
        crossoverFlatBlockQuadraticLagCoefficient a s t u v d e h := by
    rw [hEntry]
    unfold crossoverFlatBlockQuadraticLagCoefficient
    rw [add_assoc,ginibreFlatAugmentedSiteEdge_inv_offset a hA s v i (h+e)]
    have hEq : i+d=(i+h)+(d-h) := by abel
    rw [hEq,ginibreFlatAugmentedSiteEdge_inv_offset a hA u t (i+h) (d-h)]
  have hLeft : C⁻¹*ginibreShiftedBlockPerturbation s t d X=
      ∑ i,(G⁻¹*A i) ⊗ₖ X i := by
    change C⁻¹*(∑ i,A i ⊗ₖ X i)=_
    rw [hInv,Matrix.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]
  have hRight : C⁻¹*ginibreShiftedBlockPerturbation u v e Y=
      ∑ j,(G⁻¹*B j) ⊗ₖ Y j := by
    change C⁻¹*(∑ j,B j ⊗ₖ Y j)=_
    rw [hInv,Matrix.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]
  have hRow (i : J) :
      (((G⁻¹*A i) ⊗ₖ X i)*(∑ j,(G⁻¹*B j) ⊗ₖ Y j)).trace=
        ∑ j,((G⁻¹*A i)*(G⁻¹*B j)).trace*(X i*Y j).trace := by
    rw [Matrix.mul_sum,Matrix.trace_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Matrix.mul_kronecker_mul,Matrix.trace_kronecker]
  have hSum (i : J) :
      (∑ j,((G⁻¹*A i)*(G⁻¹*B j)).trace*(X i*Y j).trace)=
        ∑ h : J,crossoverFlatBlockQuadraticLagCoefficient a s t u v d e h*(X i*Y (i+h)).trace := by
    rw [← Equiv.sum_comp (Equiv.addLeft i)]
    apply Finset.sum_congr rfl
    intro h _
    exact congrArg (·*(X i*Y (i+h)).trace) (hTerm i h)
  rw [hLeft,hRight,Matrix.sum_mul,Matrix.trace_sum]
  simp_rw [hRow,hSum]
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]

/-- The pure radial quadratic term uses only the site-to-site inverse
and the cyclic correlations of the centered Wishart matrices. -/
theorem trace_sq_ginibreFlatInverse_radial (k : ℕ) (a : ℂ)
    (hA : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) a).det)
    (σ : J→Matrix (Fin k) (Fin k) ℂ) :
    let C := ginibreFlatAugmentedSiteEdge (l+1) a ⊗ₖ (1:Matrix (Fin k×Fin k) (Fin k×Fin k) ℂ)
    ((C⁻¹*ginibreFlatRadialLinearPerturbation σ)^2).trace=
      ∑ h : J,crossoverFlatBlockQuadraticLagCoefficient a true true true true 0 0 h*
        ∑ i : J,(k:ℂ)*(σ i*σ (i+h)).trace := by
  intro C
  let X (i : J) := (1:Matrix (Fin k) (Fin k) ℂ) ⊗ₖ σ i
  have hX : ginibreFlatRadialLinearPerturbation σ=ginibreShiftedBlockPerturbation true true 0 X := by
    simp [ginibreFlatRadialLinearPerturbation,ginibreShiftedBlockPerturbation,ginibreSiteEdgeLabel,X]
  rw [pow_two,hX,trace_ginibreFlatInverse_shiftedBlock_pair a hA]
  simp only [X,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.trace_kronecker,Matrix.trace_one,
    Fintype.card_fin]

theorem tendsto_crossoverFlatBlockQuadraticLagCoefficient
    {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1)
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀))
    (hA : δ≤1-‖a₀‖^2) (hBulk : ∀ᶠ n in atTop, δ≤1-‖a n‖^2)
    (L : ℕ→ℕ) (hL : Tendsto L atTop atTop)
    (s t u v : Bool) (d e h : ℤ) :
    Tendsto (fun n ↦ crossoverFlatBlockQuadraticLagCoefficient (l:=L n) (a n)
      s t u v (Int.cast d) (Int.cast e) (Int.cast h)) atTop
      (𝓝 (crossoverRankOneInfiniteFlatAugmentedInverse a₀ v s (h+e)*
        crossoverRankOneInfiniteFlatAugmentedInverse a₀ t u (d-h))) := by
  have hF := tendsto_crossoverRankOneFlatAugmentedInverse_int_lag hδ hδ₁
    a a₀ ha hA hBulk L hL (fun _ ↦ 0) v s (h+e)
  have hG := tendsto_crossoverRankOneFlatAugmentedInverse_int_lag hδ hδ₁
    a a₀ ha hA hBulk L hL (fun _ ↦ 0) t u (d-h)
  simpa only [zero_add,Int.cast_add,Int.cast_sub,crossoverFlatBlockQuadraticLagCoefficient] using hF.mul hG

theorem exists_crossoverFlatBlockQuadraticLagCoefficient_geometric {δ : ℝ} (hδ : 0<δ) :
    ∃ C r : ℝ, 0<C ∧ 0<r ∧ r<1 ∧
      ∀ l : ℕ, 3≤l+1 → ∀ a : ℂ, δ≤1-‖a‖^2 →
      ∀ (s t u v : Bool) (d e h : Fin (l+1)), (e=0 ∨ e=1 ∨ e= -1) →
        ‖crossoverFlatBlockQuadraticLagCoefficient a s t u v d e h‖≤C*r^(cyclicBlockDistance h 0) := by
  obtain ⟨C,r,hC,hr,hr₁,H⟩ := exists_crossoverRankOneFlatInverse_entry_geometric hδ
  refine ⟨C^2*r⁻¹,r,by positivity,hr,hr₁,?_⟩
  intro l hl a ha s t u v d e h he
  have hDist := (cyclicBlockDistance_triangle h (h+e) 0).trans
    (Nat.add_le_add_right (cyclicBlockDistance_add_le_one he h) _)
  have hPow : r^(cyclicBlockDistance (h+e) 0)≤r⁻¹*r^(cyclicBlockDistance h 0) := by
    have h₀ := pow_le_pow_of_le_one hr.le hr₁.le hDist
    rw [pow_add,pow_one] at h₀
    rw [inv_mul_eq_div]
    exact (le_div_iff₀ hr).mpr (by simpa only [mul_comm] using h₀)
  have hF := H l hl a ha v s (h+e) 0
  have hB := H l hl a ha t u (d-h) 0
  have hF' := hF.trans (mul_le_mul_of_nonneg_left hPow hC.le)
  have hB' := hB.trans (mul_le_of_le_one_right hC.le (pow_le_one₀ hr.le hr₁.le))
  unfold crossoverFlatBlockQuadraticLagCoefficient
  rw [norm_mul]
  exact (mul_le_mul hF' hB' (norm_nonneg _) (by positivity)).trans_eq (by ring)

end NHBandPoisson
