module

public import NHBandPoisson.PhysicalBarycenterLaplaceObservables

/-! A test of the continuous barycenter mark is approximated by
its values at representative locations of the physical pieces. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Matrix ComplexConjugate CompactlySupported Classical

namespace NHBandPoisson

open FinitePlanarPoisson PlanarVagueMeasure

theorem abs_markEnergy_sub_pieceTests_le
    {J I : Type*} [Fintype J] [Fintype I] (x : J→ℂ) (t : J→ℝ)
    {B : Set ℂ} {a : ℂ} (ha : a∉B) (marked : I→J→Prop)
    (f : ℂ×ℝ→ℝ) (g : I→ C_c(ℂ,ℝ)) (ξ : ℝ)
    (hUnique : ∀ j,x j∈B → ∃! i,marked i j)
    (hClose : ∀ i j,x j∈B → marked i j → |f (x j,t j)-g i (x j)|≤ξ) :
    |(∑ j,if x j∈B then f (x j,t j) else 0)-
      ∑ i,testIntegral (g i) (configuration (windowState B (maskedPositions x a (marked i))))|≤
      ξ*(∑ j,if x j∈B then (1:ℝ) else 0) := by
  simp_rw [testIntegral_maskedWindowState_eq_sum ha]
  rw [Finset.sum_comm,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  by_cases hj : x j∈B
  · obtain ⟨i,hi,hOnly⟩ := hUnique j hj
    simp only [ite_eq_left hj,mul_one]
    rw [Finset.sum_eq_single i,ite_eq_left (And.intro hj hi)]
    · exact hClose i j hj hi
    · intro b _ hb
      rw [ite_eq_right (fun h ↦ hb (hOnly b h.2))]
    · simp
  · simp [hj]

variable {W L : ℕ}

def physicalPieceTestEnergy {I : Type*} [Fintype I] (gR gL : I→ C_c(ℂ,ℝ))
    (q : PhysicalLeafView I→PlanarVagueMeasure) : ℝ :=
  ∑ i,(testIntegral (gR i) (q (.inr (false,i)))+testIntegral (gL i) (q (.inr (true,i))))

theorem continuous_physicalPieceTestEnergy {I : Type*} [Fintype I] (gR gL : I→ C_c(ℂ,ℝ)) :
    Continuous (physicalPieceTestEnergy gR gL) :=
  continuous_finsetSum _ fun i _ ↦
    ((continuous_testIntegral (gR i)).comp (continuous_apply _)).add
      ((continuous_testIntegral (gL i)).comp (continuous_apply _))

theorem physicalPieceTestEnergy_nonneg {I : Type*} [Fintype I] {gR gL : I→ C_c(ℂ,ℝ)}
    (hR : ∀ i,0≤gR i) (hL : ∀ i,0≤gL i) (q : PhysicalLeafView I→PlanarVagueMeasure) :
    0≤physicalPieceTestEnergy gR gL q :=
  Finset.sum_nonneg fun i _ ↦ add_nonneg (integral_nonneg (hR i)) (integral_nonneg (hL i))

set_option maxHeartbeats 1700000 in
theorem abs_periodicBarycenterEnergy_sub_pieceTests_le
    {I : Type*} [Fintype I] (P : OpenPathPartition L) (e : I≃P.Leaf) (hL : 0<L)
    (s : ℝ) (z : ℂ) {B : Set ℂ} {a : ℂ} (ha : a∉B) (A : BandMatrix W L)
    (hSep : A.charpoly.Separable) (hSep' : Aᴴ.charpoly.Separable)
    {ε ξ d : ℝ}
    (hMass : A∈partitionUnitEigenvectorsHighMassEvent P ((fun w : ℂ ↦ (s:ℂ)*(w-z)) ⁻¹' B) ε)
    (u : I→ℝ) (hU : ∀ i,u i∈Icc (0:ℝ) 1)
    (hD : ∀ i,((P.leafLength (e i):ℝ)/(L:ℝ))+ε+
      |(P.leafStart (e i):ℝ)/(L:ℝ)-u i|≤d)
    (fR fL : ℂ×ℝ→ℝ) (gR gL : I→ C_c(ℂ,ℝ))
    (hGR : ∀ i,∀ w∈B,gR i w=fR (w,u i)) (hGL : ∀ i,∀ w∈B,gL i w=fL (w,u i))
    (hFR : ∀ w∈B,∀ x∈Icc (0:ℝ) 1,∀ y∈Icc (0:ℝ) 1,|x-y|≤d → |fR (w,x)-fR (w,y)|≤ξ)
    (hFL : ∀ w∈B,∀ x∈Icc (0:ℝ) 1,∀ y∈Icc (0:ℝ) 1,|x-y|≤d → |fL (w,x)-fL (w,y)|≤ξ) :
    |periodicBarycenterEnergy s z B fR fL A-
      physicalPieceTestEnergy gR gL (physicalLeafWindowObservation P e s z a B ε A)|≤
      (2*ξ)*(scaledBandWindowCount s z B A:ℝ) := by
  let x j := (s:ℂ)*(orderedEigenvalues A j-z)
  let y j := (s:ℂ)*(conj (orderedEigenvalues Aᴴ j)-z)
  let U := (fun w : ℂ ↦ (s:ℂ)*(w-z)) ⁻¹' B
  let M (V : BandMatrix W L) (i : I) (j : Fin (Fintype.card (Site W L))) :=
    1-ε≤orderedRightLineLeafMass P (e i) j V
  have hUnique (w₀ : ℂ) (hw₀ : w₀∈U) {v : BandVector W L} (hv : totalMass v=1)
      (hV : RightEigenpair A w₀ v ∨ LeftEigenpair A w₀ v) :
      ∃! i : I,1-ε≤∑ b∈P.leafBlocks (e i),blockMass v b := by
    have he : ∃! i : P.Leaf,1-ε≤∑ b∈P.leafBlocks i,blockMass v b := by
      rcases hV with h | h
      · exact hMass.1 w₀ hw₀ v hv h
      · exact hMass.2 w₀ hw₀ v hv h
    obtain ⟨i,hi,hOnly⟩ := he
    refine ⟨e.symm i,by simpa only [Equiv.apply_symm_apply] using hi,?_⟩
    intro j hj
    apply e.injective
    rw [Equiv.apply_symm_apply]
    exact hOnly _ hj
  have hLoc (V : BandMatrix W L) (hV : V.charpoly.Separable) (i : I) (j : Fin (Fintype.card (Site W L)))
      (hM : M V i j) : |orderedRightLineBlockBarycenter V j-u i|≤d := by
    obtain ⟨v,hv,_,hProj⟩ := orderedRightLine_spec hV j
    have h₀ : 1-ε≤∑ b∈P.leafBlocks (e i),blockMass v b := by
      unfold M at hM
      rwa [orderedRightLineLeafMass_lineProjector P (e i) hProj] at hM
    rw [orderedRightLineBlockBarycenter_lineProjector hProj]
    exact (abs_sub_le _ ((P.leafStart (e i):ℝ)/(L:ℝ)) _).trans
      ((add_le_add (P.abs_blockBarycenter_sub_leafStart_le hL (e i) hv h₀) le_rfl).trans (hD i))
  have hUniqR j (hj : x j∈B) : ∃! i : I,M A i j := by
    obtain ⟨v,hv,hR,hProj⟩ := orderedRightLine_spec hSep j
    have he (i : I) : M A i j↔1-ε≤∑ b∈P.leafBlocks (e i),blockMass v b := by
      unfold M
      rw [orderedRightLineLeafMass_lineProjector P (e i) hProj]
    simpa only [he] using hUnique (orderedEigenvalues A j) (show orderedEigenvalues A j∈U from hj) hv (Or.inl hR)
  have hUniqL j (hj : y j∈B) : ∃! i : I,M Aᴴ i j := by
    obtain ⟨v,hv,hR,hProj⟩ := orderedRightLine_spec hSep' j
    let w := conj (orderedEigenvalues Aᴴ j)
    have hL' : LeftEigenpair A w v := by
      unfold LeftEigenpair
      rw [show Complex.conjCLE w=orderedEigenvalues Aᴴ j from star_star _]
      exact hR
    have he (i : I) : M Aᴴ i j↔1-ε≤∑ b∈P.leafBlocks (e i),blockMass v b := by
      unfold M
      rw [orderedRightLineLeafMass_lineProjector P (e i) hProj]
    simpa only [he] using hUnique w (show w∈U from hj) hv (Or.inr hL')
  have hApproxR := abs_markEnergy_sub_pieceTests_le x (orderedRightLineBlockBarycenter A) ha (M A) fR gR ξ
    hUniqR (fun i j hj hm ↦ by
      rw [hGR i (x j) hj]
      exact hFR (x j) hj _ (orderedRightLineBlockBarycenter_mem_unitInterval A j)
        _ (hU i) (hLoc A hSep i j hm))
  have hApproxL := abs_markEnergy_sub_pieceTests_le y (orderedRightLineBlockBarycenter Aᴴ) ha (M Aᴴ) fL gL ξ
    hUniqL (fun i j hj hm ↦ by
      rw [hGL i (y j) hj]
      exact hFL (y j) hj _ (orderedRightLineBlockBarycenter_mem_unitInterval Aᴴ j)
        _ (hU i) (hLoc Aᴴ hSep' i j hm))
  have hCountR : (∑ j,if x j∈B then (1:ℝ) else 0)=(scaledBandWindowCount s z B A:ℝ) := by
    rw [scaledBandWindowCount_cast_eq_sum]
    apply Finset.sum_congr rfl
    intro j _
    change (if x j∈B then (1:ℝ) else 0)=B.indicator (1:ℂ→ℝ) (x j)
    by_cases h : x j∈B <;> simp [h,indicator]
  have hCountL : (∑ j,if y j∈B then (1:ℝ) else 0)=(scaledBandWindowCount s z B A:ℝ) :=
    sum_unfoldedAdjoint_windowIndicator_eq A s z B
  rw [hCountR] at hApproxR
  rw [hCountL] at hApproxL
  have h := (abs_add_le _ _).trans (add_le_add hApproxR hApproxL)
  simpa only [physicalPieceTestEnergy,Finset.sum_add_distrib,periodicBarycenterEnergy,
    physicalLeafWindowObservation,physicalLeafWindowStates,physicalRightLeafWindowState,
    physicalLeftLeafWindowState,show ∀ a b c d : ℝ,(a-b)+(c-d)=(a+c)-(b+d) by intros; ring,
    ← add_mul,← two_mul,mul_assoc] using h

end NHBandPoisson
