module

public import NHBandPoisson.GinibreFrameTriangularTaylor
public import NHBandPoisson.GinibrePositiveFrameCyclicExpansion

/-! The cyclic marked action agrees to quadratic order with the pinned tangent energy. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace NHBandPoisson

variable {k L : ℕ}
local notation "M" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "X" => HermitianMatrixCoordinates (k+1)

theorem abs_trace_sq_sub_le (A B : M) :
    |(A*A).trace.re-(B*B).trace.re| ≤ (k+1:ℝ)*((‖A‖+‖B‖)*‖A-B‖) := by
  rw [← Complex.sub_re,← Matrix.trace_sub]
  refine (norm_trace_le_card_mul_l2_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [show A*A-B*B=(A-B)*A+B*(A-B) by noncomm_ring]
  calc
    _ ≤ ‖(A-B)*A‖+‖B*(A-B)‖ := norm_add_le _ _
    _ ≤ ‖A-B‖*‖A‖+‖B‖*‖A-B‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = _ := by ring

private theorem abs_frameFrobeniusSq_sub_le {A B : M}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    |ginibreComplexFrobeniusSq A-ginibreComplexFrobeniusSq B| ≤
      (k+1:ℝ)*((‖A‖+‖B‖)*‖A-B‖) := by
  simpa only [ginibreComplexFrobeniusSq_eq_trace_re,hA.eq,hB.eq] using abs_trace_sq_sub_le A B

theorem abs_frameMassMarkedAction_sub_tangentQuadratic
    (H : Fin L → Mˣ) (x : Fin L → X) (s : Fin L → ℝ)
    (hInc : ∀ i, (frameMassIncrement (finRotate L) H i).val=ginibreFrameTriangular (x i))
    (hs : ∀ i, 0≤s i) (hs' : ∀ i, s i≤1/40)
    (hN : ∀ i, ‖ginibreFrameShear (x i)‖≤s i) (ha : ∀ i j, |(x i).1 j/2|≤s i)
    {q : ℝ} (hq : 0≤q) (hq' : q≤1) :
    |frameMassMarkedAction (frameMassGram ∘ H)
      (frameMassThreePointAverage (finRotate L) (frameMassGram ∘ H)) q -
        ginibrePositiveFrameQuadratic q x| ≤
      1000*(k+1:ℝ)*∑ i, (s i+s ((finRotate L).symm i))^3 := by
  let e := finRotate L
  let g := frameMassIncrement e H
  let A (i : Fin L) := ginibrePositiveLeftGramDeviation (g i)
  let B (i : Fin L) := ginibrePositiveRightGramDeviation (g i)
  let Y (i : Fin L) := hermitianMatrixOfCoordinates (x i)
  let u (i : Fin L) := s i+s (e.symm i)
  let c := (k+1:ℝ)
  have hc : 0≤c := by positivity
  have hu (i : Fin L) : 0≤u i := add_nonneg (hs _) (hs _)
  have hSmall (i : Fin L) : s i≤1/4 := (hs' i).trans (by norm_num)
  have hYY (i : Fin L) : ‖Y i‖≤4*s i := by
    rw [show Y i=ginibreFrameLinearPart (x i)+(ginibreFrameLinearPart (x i))ᴴ from
      (ginibreFrameLinearPart_add_conjTranspose (x i)).symm]
    have h := (ginibreFrameTriangular_taylor (x i) (hs i) (hSmall i) (hN i) (ha i)).1
    exact (norm_add_le _ _).trans (by rw [Matrix.l2_opNorm_conjTranspose]; linarith)
  have hGa (i : Fin L) : ‖A i-Y i‖≤28*(s i)^2 := by
    change ‖frameMassGram (g i)-1-Y i‖≤_
    rw [frameMassGram,hInc i]
    exact (ginibreFrameTriangular_gram_taylor (x i) (hs i) (hSmall i) (hN i) (ha i)).1
  have hGb (i : Fin L) : ‖B i-Y i‖≤28*(s i)^2 := by
    change ‖(g i).valᴴ*(g i).val-1-Y i‖≤_
    rw [hInc i]
    exact (ginibreFrameTriangular_gram_taylor (x i) (hs i) (hSmall i) (hN i) (ha i)).2
  have hLin (Z : M) (i : Fin L) (hZ : ‖Z-Y i‖≤28*(s i)^2) : ‖Z‖≤5*s i := by
    rw [show Z=(Z-Y i)+Y i by abel]
    refine (norm_add_le _ _).trans ((add_le_add hZ (hYY i)).trans ?_)
    nlinarith [mul_nonneg (hs i) (show 0≤(1/40:ℝ)-s i by linarith [hs' i])]
  have hA (i : Fin L) : ‖A i‖≤5*s i := hLin _ _ (hGa i)
  have hB (i : Fin L) : ‖B i‖≤5*s i := hLin _ _ (hGb i)
  have hNB (i : Fin L) : ‖A i‖+‖B (e.symm i)‖≤5*u i := by
    unfold u
    linarith [hA i,hB (e.symm i)]
  have hChart (i : Fin L) : ‖A i‖+‖B (e.symm i)‖≤1/4 :=
    (hNB i).trans (by unfold u; linarith [hs' i,hs' (e.symm i)])
  let Q := ((1-q)/3)*(∑ i, ginibreComplexFrobeniusSq (B (e.symm i))) +
    ((2*q-1)/18)*(∑ i, ginibreComplexFrobeniusSq (A i-B (e.symm i)))
  let f := frameMassMarkedAction (frameMassGram ∘ H) (frameMassThreePointAverage e (frameMassGram ∘ H)) q
  have hRaw : |f-Q|≤6*c*∑ i, (‖A i‖+‖B (e.symm i)‖)^3 :=
    abs_frameMassMarkedAction_sub_gramQuadratic e H hq hq' hChart
  have hAct : |f-Q|≤750*c*∑ i, (u i)^3 := by
    refine hRaw.trans ?_
    simp only [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have h := pow_le_pow_left₀ (show 0≤‖A i‖+‖B (e.symm i)‖ by positivity) (hNB i) 3
    calc
      _ ≤ (6*c)*(5*u i)^3 := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  have hAH (i : Fin L) : (A i).IsHermitian :=
    (frameMassGram_posDef _).isHermitian.sub Matrix.PosDef.one.isHermitian
  have hBH (i : Fin L) : (B i).IsHermitian :=
    (Matrix.isHermitian_conjTranspose_mul_self _).sub Matrix.PosDef.one.isHermitian
  have hYH (i : Fin L) : (Y i).IsHermitian := isHermitian_hermitianMatrixOfCoordinates _
  have hSq₁ (i : Fin L) :
      |ginibreComplexFrobeniusSq (B (e.symm i))-ginibreComplexFrobeniusSq (Y (e.symm i))|
        ≤252*c*(u i)^3 := by
    let j := e.symm i
    have hj : s j≤u i := le_add_of_nonneg_left (hs i)
    refine (abs_frameFrobeniusSq_sub_le (hBH j) (hYH j)).trans ?_
    calc
      _ ≤ c*((9*u i)*(28*(u i)^2)) := by
        apply mul_le_mul_of_nonneg_left _ hc
        apply mul_le_mul
        · linarith [hB j,hYY j]
        · exact (hGb j).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hs j) hj 2) (by norm_num))
        · positivity
        · exact mul_nonneg (by norm_num) (hu i)
      _ = _ := by ring
  have hSq₂ (i : Fin L) :
      |ginibreComplexFrobeniusSq (A i-B (e.symm i))-
        ginibreComplexFrobeniusSq (Y i-Y (e.symm i))|≤252*c*(u i)^3 := by
    let j := e.symm i
    have hDiff : ‖(A i-B j)-(Y i-Y j)‖≤28*(u i)^2 := by
      rw [show (A i-B j)-(Y i-Y j)=(A i-Y i)-(B j-Y j) by abel]
      refine (norm_sub_le _ _).trans ((add_le_add (hGa i) (hGb j)).trans ?_)
      change _ ≤ 28*(s i+s j)^2
      nlinarith [mul_nonneg (hs i) (hs j)]
    have hAB : ‖A i-B j‖≤5*u i := (norm_sub_le _ _).trans (hNB i)
    have hYD : ‖Y i-Y j‖≤4*u i := (norm_sub_le _ _).trans (by unfold u; linarith [hYY i,hYY j])
    refine (abs_frameFrobeniusSq_sub_le ((hAH i).sub (hBH j)) ((hYH i).sub (hYH j))).trans ?_
    calc
      _ ≤ c*((9*u i)*(28*(u i)^2)) := by
        apply mul_le_mul_of_nonneg_left _ hc
        exact mul_le_mul (by linarith) hDiff (by positivity) (mul_nonneg (by norm_num) (hu i))
      _ = _ := by ring
  have hPerm : (∑ i, ginibreComplexFrobeniusSq (Y (e.symm i))) =
      ∑ i, ginibreComplexFrobeniusSq (Y i) := Equiv.sum_comp e.symm (fun i ↦ ginibreComplexFrobeniusSq (Y i))
  have hTan : ginibrePositiveFrameQuadratic q x =
      ((1-q)/3)*(∑ i, ginibreComplexFrobeniusSq (Y (e.symm i))) +
        ((2*q-1)/18)*(∑ i, ginibreComplexFrobeniusSq (Y i-Y (e.symm i))) := by
    rw [hPerm,ginibrePositiveFrameQuadratic]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg ginibreComplexFrobeniusSq ((hermitianMatrixOfCoordinatesLinear (k+1)).map_sub _ _)
  have hPer (a b : Fin L → ℝ) (h : ∀ i, |a i-b i|≤252*c*(u i)^3) :
      |(∑ i, a i)-(∑ i, b i)|≤252*c*∑ i, (u i)^3 := by
    rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ h i)
  have h₁ := hPer _ _ hSq₁
  have h₂ := hPer _ _ hSq₂
  have hQT : |Q-ginibrePositiveFrameQuadratic q x|≤250*c*∑ i, (u i)^3 := by
    rw [hTan]
    unfold Q
    rw [show ∀ a b a' b' p r : ℝ, p*a+r*b-(p*a'+r*b') = p*(a-a')+r*(b-b') by
      intros; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have hc₁ : |(1-q)/3|≤1/3 := abs_le.mpr ⟨by linarith,by linarith⟩
    have hc₂ : |(2*q-1)/18|≤1/18 := abs_le.mpr ⟨by linarith,by linarith⟩
    let S := ∑ i, (u i)^3
    have hS : 0≤S := Finset.sum_nonneg fun i _ ↦ pow_nonneg (hu i) _
    calc
      _ ≤ (1/3:ℝ)*(252*c*S)+(1/18)*(252*c*S) :=
        add_le_add (mul_le_mul hc₁ h₁ (abs_nonneg _) (by norm_num))
          (mul_le_mul hc₂ h₂ (abs_nonneg _) (by norm_num))
      _ ≤ _ := by nlinarith [mul_nonneg hc hS]
  change |f-ginibrePositiveFrameQuadratic q x|≤1000*c*∑ i, (u i)^3
  rw [show f-ginibrePositiveFrameQuadratic q x=(f-Q)+(Q-ginibrePositiveFrameQuadratic q x) by ring]
  exact (abs_add_le _ _).trans ((add_le_add hAct hQT).trans_eq (by ring))

end NHBandPoisson
