module

public import NHBandPoisson.CrossoverBulkPositiveSectorAction
public import NHBandPoisson.CrossoverSourcePositiveDefectRetainedVolume
public import NHBandPoisson.CrossoverSourcePositiveTranslatedHaar

/-! Each shifted positive Haar collar sector splits into independent
deleted-site Haar factors and the retained quartic-weighted Gaussian. -/

@[expose] public noncomputable section

open Matrix MeasureTheory WithLp Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "K[" k "]" => GinibreHermitianComponent (k+1)
local notation "Y[" k "," n "]" => (Fin n→HermitianMatrixCoordinates (k+1))
local notation "U[" k "," n "]" => (K[k] → RingIncrements (n+1))
local notation "loss[" k "]" => (12*(48*(k+1:ℝ))^2*8^4*(Fintype.card K[k]:ℝ))

set_option maxHeartbeats 14500000 in
theorem exists_crossoverBulkSourcePositiveTranslatedHaar_sector_envelope_with_retained (k : ℕ) {δ : ℝ}
    (hδ : 0<δ) (hδ₁ : δ≤1) :
    ∃ c r : ℝ, 0<c ∧ c≤1 ∧ 0<r ∧ ∀ ε>0, ε≤r →
      ∃ (ρ : ℝ) (m : ℕ) (θ b : ℝ), 0<ρ ∧ 0<m ∧ 0<θ ∧ 0<b ∧
      (∀ n (u : U[k,n]), crossoverSourcePositiveDefectCollarSet ρ m (crossoverSourcePositiveHaarChart u)=∅ →
        u∈ginibreFrameClippingBox ε) ∧
      (∀ n (u : U[k,n]) i, i∉crossoverSourcePositiveDefectCollarSet ρ m (crossoverSourcePositiveHaarChart u) →
        ∀ p, |ginibreHermitianTangentComponent (ginibreFrameClosedTangentField u i) p|≤ε) ∧
      ∀ (n : ℕ) (a : ℂ) (C : M[k+1]), C.trace=0 → ‖a‖^2≤1-δ →
      ∀ {B W : ℝ}, 0≤B →
      (∃ t : ℝ, 0≤t ∧ ‖(a • (1:M[k+1])+C).det‖^2=t^Fintype.card (Fin (k+1)) ∧ |t-‖a‖^2|≤16*B^2) →
      16*B^2≤δ/2 → 0≤W → ∀ (D : Finset (Fin (n+1))) (y : Y[k,n]),
      crossoverSourcePositiveDefectCollarSet ρ m y=D →
      let q := ‖a‖^2
      let R := 16*B^2*((n+1:ℝ)*(k+1:ℝ)*(2+2*ε/3))
      let Z := crossoverPinnedPositiveDefectSplit D y
      let f := ginibreFrameCloseCoordinates y
      let E := insert (Fin.last n) D
      crossoverSourcePositiveTranslatedHaarWeight W a C y *
        ENNReal.ofReal (Real.exp (W*θ*ginibreRingPhysicalSchurCost (crossoverSourcePositiveHaarChartBack y) C +
          (δ/64)*W*∑ i∈E,crossoverPositiveDefectSiteCost (f i))) ≤
        ENNReal.ofReal (Real.exp (W*R-b*W*D.card))*
          crossoverPositiveDefectBadWeight (k:=k) D (δ/16) W Z.1 *
          crossoverSourcePositiveDefectRetainedShiftWeight (k:=k) D q c ε W loss[k] Z.2 := by
  obtain ⟨c,r,hc,hc₁,hr,hAct⟩ := exists_crossoverBulkSourcePositive_sector_action_le_with_terminal_reserve k hδ
  refine ⟨c,r,hc,hc₁,hr,?_⟩
  intro ε hε hCut
  obtain ⟨ρ,m,θ,b,hρ,hm,hθ,hb,hAction⟩ := hAct ε hε hCut
  have hRet (n : ℕ) (u : U[k,n]) (i : Fin (n+1))
      (hi : i∉crossoverSourcePositiveDefectCollarSet ρ m (crossoverSourcePositiveHaarChart u)) :
      ∀ p, |ginibreHermitianTangentComponent (ginibreFrameClosedTangentField u i) p|≤ε := by
    have hDet : ‖((0:ℂ) • (1:M[k+1])+(0:M[k+1])).det‖^2=(0:ℝ)^Fintype.card (Fin (k+1)) := by simp
    obtain ⟨hGood,hSub,_⟩ := hAction n u 0 0 (Matrix.trace_zero _ _)
      (by simpa using sub_nonneg.mpr hδ₁) 0 le_rfl ⟨0,le_rfl,hDet,by simp⟩ (by simpa using (half_pos hδ).le)
    exact hGood i (fun h ↦ hi (hSub h))
  refine ⟨ρ,m,θ,b,hρ,hm,hθ,hb,?_,hRet,?_⟩
  · intro n u hEmpty i p
    exact hRet n u i (by rw [hEmpty]; exact Finset.notMem_empty _) p
  intro n a C hC hBulk B W hB hSpec hSmall hW D y hy q R Z f E
  let u := crossoverSourcePositiveHaarChartBack y
  let x := ginibreFrameCloseCoordinates y
  let e := finRotate (n+1)
  let z := crossoverPositiveDefectZeroExtend E (fun i ↦ ginibreHermitianTangentComponent (Z.2 i))
  let A := crossoverPositiveDefectPrecision k q c E
  let F := ginibreAdjacentSumOn (crossoverPositiveRegularEdges E) e
    (crossoverPositivePairCoordinateRemainder (k := k) q ∘ ginibreEuclideanClip ε)
  have hx : ginibreFrameClosedTangentField u=x := crossoverSourcePositiveHaarChartBack_closedTangentField y
  have hL : (Finset.univ.filter fun i ↦ crossoverSourcePositiveDefectTaper e
      (Finset.univ.filter fun i ↦ ρ<‖x i‖) m i<1)=D := hy
  obtain ⟨_,_,hMain⟩ := hAction n u a C hC hBulk B hB hSpec hSmall
  dsimp only at hMain
  rw [hx,hL] at hMain
  have hMask : crossoverPositiveDefectCoordinates E x=z := by
    funext p
    obtain ⟨i,j⟩ := p
    by_cases hi : i∈E
    · simp [crossoverPositiveDefectCoordinates,z,crossoverPositiveDefectZeroExtend,hi]
    · simp only [crossoverPositiveDefectCoordinates,z,crossoverPositiveDefectZeroExtend,
        ite_eq_right hi,dite_eq_right hi]
      have h := crossoverPinnedPositiveDefectSplit_closed_good D y (⟨i,hi⟩ : {i // i∉E})
      exact congrArg (fun t : HermitianMatrixCoordinates (k+1) ↦ ginibreHermitianTangentComponent t j) h.symm
  have hBad (i : D.erase (Fin.last n)) : crossoverPositiveDefectSiteCost (Z.1 i)=crossoverPositiveDefectSiteCost (x i) := by
    rw [crossoverPinnedPositiveDefectSplit_closed_bad]
  have hBd : (∑ i : D.erase (Fin.last n), crossoverPositiveDefectSiteCost (Z.1 i)) =
      ∑ i ∈ D.erase (Fin.last n), crossoverPositiveDefectSiteCost (x i) := by
    simp_rw [hBad]
    simpa only [Finset.attach_eq_univ] using (Finset.sum_attach (D.erase (Fin.last n)) (fun i ↦ crossoverPositiveDefectSiteCost (x i)))
  rw [hMask] at hMain
  have hCost : (∑ i : D.erase (Fin.last n),crossoverPositiveDefectSiteCost (Z.1 i)) ≤
      ∑ i∈E,crossoverPositiveDefectSiteCost (x i) := by
    rw [hBd]
    exact Finset.sum_le_sum_of_subset_of_nonneg ((Finset.erase_subset _ _).trans (Finset.subset_insert _ _))
      (fun _ _ _ ↦ crossoverPositiveDefectSiteCost_nonneg _)
  have hH := crossoverPinnedPositiveDefectSplit_sum D y ginibreFrameHaarLogDensity
  have h := crossoverSourcePositiveTranslatedHaarWeight_eq_exp W a C y
  dsimp only at h
  rw [hx] at h
  rw [h]
  unfold crossoverPositiveDefectBadWeight crossoverSourcePositiveDefectRetainedShiftWeight
    crossoverPositiveDefectRetainedWeight
  change _ ≤ ENNReal.ofReal (Real.exp (W*R-b*W*D.card))*
    ENNReal.ofReal (Real.exp (∑ i, (ginibreFrameHaarLogDensity (Z.1 i)-((δ/16)/4)*W*crossoverPositiveDefectSiteCost (Z.1 i))))*
    (ENNReal.ofReal (Real.exp ((∑ i, ginibreFrameHaarLogDensity (Z.2 i))-W*(z ⬝ᵥ A *ᵥ z)-W*F (toLp 2 z)))*
      ENNReal.ofReal (Real.exp (loss[k]*W*crossoverSourcePositiveDefectClippedQuartic ε (toLp 2 z))))
  simp_rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  rw [hH,Finset.sum_sub_distrib,← Finset.mul_sum]
  have h' := mul_le_mul_of_nonneg_left hMain hW
  have hReserve := mul_le_mul_of_nonneg_left hCost (show 0≤(δ/64)*W by positivity)
  dsimp only [A,F,R,q,u,Z,e,f] at h' hReserve ⊢
  linarith only [h',hReserve]

theorem exists_crossoverBulkSourcePositiveTranslatedHaar_sector_envelope (k : ℕ) {δ : ℝ}
    (hδ : 0<δ) (hδ₁ : δ≤1) :
    ∃ c r : ℝ, 0<c ∧ c≤1 ∧ 0<r ∧ ∀ ε>0, ε≤r →
      ∃ (ρ : ℝ) (m : ℕ) (θ b : ℝ), 0<ρ ∧ 0<m ∧ 0<θ ∧ 0<b ∧
      (∀ n (u : U[k,n]), crossoverSourcePositiveDefectCollarSet ρ m (crossoverSourcePositiveHaarChart u)=∅ →
        u∈ginibreFrameClippingBox ε) ∧
      ∀ (n : ℕ) (a : ℂ) (C : M[k+1]), C.trace=0 → ‖a‖^2≤1-δ →
      ∀ {B W : ℝ}, 0≤B →
      (∃ t : ℝ, 0≤t ∧ ‖(a • (1:M[k+1])+C).det‖^2=t^Fintype.card (Fin (k+1)) ∧ |t-‖a‖^2|≤16*B^2) →
      16*B^2≤δ/2 → 0≤W → ∀ (D : Finset (Fin (n+1))) (y : Y[k,n]),
      crossoverSourcePositiveDefectCollarSet ρ m y=D →
      let q := ‖a‖^2
      let R := 16*B^2*((n+1:ℝ)*(k+1:ℝ)*(2+2*ε/3))
      let Z := crossoverPinnedPositiveDefectSplit D y
      let f := ginibreFrameCloseCoordinates y
      let E := insert (Fin.last n) D
      crossoverSourcePositiveTranslatedHaarWeight W a C y *
        ENNReal.ofReal (Real.exp (W*θ*ginibreRingPhysicalSchurCost (crossoverSourcePositiveHaarChartBack y) C +
          (δ/64)*W*∑ i∈E,crossoverPositiveDefectSiteCost (f i))) ≤
        ENNReal.ofReal (Real.exp (W*R-b*W*D.card))*
          crossoverPositiveDefectBadWeight (k:=k) D (δ/16) W Z.1 *
          crossoverSourcePositiveDefectRetainedShiftWeight (k:=k) D q c ε W loss[k] Z.2 := by
  obtain ⟨c,r,hc,hc₁,hr,H⟩ :=
    exists_crossoverBulkSourcePositiveTranslatedHaar_sector_envelope_with_retained k hδ hδ₁
  refine ⟨c,r,hc,hc₁,hr,?_⟩
  intro ε hε hεr
  obtain ⟨ρ,m,θ,b,hρ,hm,hθ,hb,hChart,_,HB⟩ := H ε hε hεr
  exact ⟨ρ,m,θ,b,hρ,hm,hθ,hb,hChart,HB⟩

end NHBandPoisson
