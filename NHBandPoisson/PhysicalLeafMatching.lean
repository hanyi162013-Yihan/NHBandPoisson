module

public import NHBandPoisson.PeriodicPartitionLeafSpectrumApproximation
public import NHBandPoisson.PeriodicPartitionWindowMassLimit
public import NHBandPoisson.ProportionalPartitionLeafSeparation

/-! When the cut spectrum is separated, a geometric matching of the
two spectra must respect the physical high-mass piece. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Filter Set
open scoped Topology Matrix

namespace NHBandPoisson

open FinitePlanarPoisson

def selectedWindowActiveEquiv {J : Type*} [Fintype J] (B : Set ℂ) (x : J→ℂ) :
    ↥(selectedIndices B x)≃↥(Finset.range (windowState B x).1) :=
  (Fintype.equivFin (selectedIndices B x)).trans
    { toFun := fun i ↦ ⟨i.val,Finset.mem_range.mpr i.isLt⟩
      invFun := fun i ↦ ⟨i.val,Finset.mem_range.mp i.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

theorem windowState_selectedWindowActiveEquiv {J : Type*} [Fintype J] (B : Set ℂ) (x : J→ℂ)
    (i : ↥(selectedIndices B x)) :
    (windowState B x).2 (selectedWindowActiveEquiv B x i).val=x i.val := by
  unfold windowState enumeratedState
  change (if h : ((Fintype.equivFin (selectedIndices B x)) i).val<Fintype.card (selectedIndices B x)
    then x (((Fintype.equivFin (selectedIndices B x)).symm ⟨_,h⟩).val) else 0)=x i.val
  rw [dite_eq_left ((Fintype.equivFin (selectedIndices B x)) i).isLt]
  simp

theorem exists_windowIndexEquiv_of_matchesWithin {J K : Type*} [Fintype J] [Fintype K]
    (B : Set ℂ) (x : J→ℂ) (y : K→ℂ) {r : ℝ}
    (h : MatchesWithin r (windowState B x) (windowState B y)) :
    ∃ e : ↥(selectedIndices B x)≃↥(selectedIndices B y),
      ∀ i, dist (x i.val) (y (e i).val)≤r := by
  obtain ⟨e,hE⟩ := h
  let ex := selectedWindowActiveEquiv B x
  let ey := selectedWindowActiveEquiv B y
  let f := ex.trans (e.trans ey.symm)
  refine ⟨f,?_⟩
  intro i
  have hSecond : ey (f i)=e (ex i) := by simp [f]
  have h := hE (ex i)
  rw [← hSecond] at h
  change ‖(windowState B x).2 (selectedWindowActiveEquiv B x i).val-
    (windowState B y).2 (selectedWindowActiveEquiv B y (f i)).val‖≤r at h
  simpa only [dist_eq_norm,windowState_selectedWindowActiveEquiv] using h

theorem mem_selectedIndices_iff {J : Type*} [Fintype J] (B : Set ℂ) (x : J→ℂ) (i : J) :
    i∈selectedIndices B x ↔ x i∈B := by
  classical
  simp [selectedIndices]

theorem dist_unfolded_eq_scale_mul_dist {s : ℝ} (hs : 0≤s) (z x y : ℂ) :
    dist ((s:ℂ)*(x-z)) ((s:ℂ)*(y-z))=s*dist x y := by
  simp only [dist_eq_norm]
  rw [show (s:ℂ)*(x-z)-(s:ℂ)*(y-z)=(s:ℂ)*(x-y) by ring,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs]

variable {W L : ℕ}

def HasPhysicalLeafMatching (P : OpenPathPartition L) (s : ℝ) (z : ℂ)
    (B : Set ℂ) (ε r : ℝ) (A : BandMatrix W L) : Prop :=
  let x j := (s:ℂ)*(orderedEigenvalues A j-z)
  let y := P.unfoldedRingLeafEigenvalues s z A
  ∃ e : ↥(selectedIndices B x)≃↥(selectedIndices B y),
    ∀ j,dist (x j.val) (y (e j).val)≤r ∧
      ∀ v : BandVector W L,totalMass v=1 →
      (RightEigenpair A (orderedEigenvalues A j.val) v ∨
        LeftEigenpair A (orderedEigenvalues A j.val) v) →
      1-ε≤∑ b∈P.leafBlocks (e j).val.1,blockMass v b

set_option maxHeartbeats 1100000 in
theorem hasPhysicalLeafMatching_of_separation
    (P : OpenPathPartition L) {s : ℝ} (hs : 0<s) (z : ℂ)
    {B : Set ℂ} {R ε τ r : ℝ} (hBR : B⊆ball (0:ℂ) R) (hε : ε<1/2)
    (hτ₁ : τ≤1) (hSmall : τ+τ≤r) (A : BandMatrix W L)
    (hMatch : MatchesWithin τ
      (windowState B (fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z)))
      (windowState B (P.unfoldedRingLeafEigenvalues s z A)))
    (hMass : A∈partitionUnitEigenvectorsHighMassEvent P ((fun w : ℂ ↦ (s:ℂ)*(w-z)) ⁻¹' B) ε)
    (hNear : A∈periodicLeafSpectrumNearEvent P ((fun w : ℂ ↦ (s:ℂ)*(w-z)) ⁻¹' B) (τ/s))
    (hSep : A∉unfoldedRingLeafSeparationFailure P s z (closedBall (0:ℂ) (R+1)) r) :
    HasPhysicalLeafMatching P s z B ε τ A := by
  let x j := (s:ℂ)*(orderedEigenvalues A j-z)
  let y := P.unfoldedRingLeafEigenvalues s z A
  obtain ⟨e,hE⟩ := exists_windowIndexEquiv_of_matchesWithin B x y hMatch
  refine ⟨e,fun j ↦ ⟨hE j,?_⟩⟩
  intro v hv hPair
  have hj : x j.val∈B := (mem_selectedIndices_iff B x _).mp j.property
  have hMatched : y (e j).val∈B := (mem_selectedIndices_iff B y _).mp (e j).property
  let w := orderedEigenvalues A j.val
  have hw : w∈(fun u : ℂ ↦ (s:ℂ)*(u-z)) ⁻¹' B := hj
  have hExists : ∃ i : P.Leaf,1-ε≤∑ b∈P.leafBlocks i,blockMass v b := by
    rcases hPair with hR | hL
    · exact (hMass.1 w hw v hv hR).exists
    · exact (hMass.2 w hw v hv hL).exists
  obtain ⟨i,hi⟩ := hExists
  have hi' : 1/2≤∑ b∈P.leafBlocks i,blockMass v b := by linarith
  obtain ⟨u,hu,hRoot⟩ := hNear w hw v hv hPair i hi'
  obtain ⟨k,hk⟩ := (mem_roots_iff_exists_orderedEigenvalues _ u).mp
    ((Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mpr hRoot)
  let l : P.LeafEigenvalue W := ⟨i,k⟩
  have hy : y l=(s:ℂ)*(u-z) := by
    change (s:ℂ)*(orderedEigenvalues _ k-z)=_
    rw [hk]
  have hClose : dist (x j.val) (y l)≤τ := by
    have hD : dist w u≤τ/s := by simpa only [mem_closedBall,dist_comm] using hu
    rw [hy,show x j.val=(s:ℂ)*(w-z) from rfl,dist_unfolded_eq_scale_mul_dist hs.le,
      mul_comm,← le_div_iff₀ hs]
    exact hD
  have hNorm : dist (x j.val) 0<R := hBR hj
  have hyU : y l∈closedBall (0:ℂ) (R+1) := by
    rw [mem_closedBall]
    have h := dist_triangle (y l) (x j.val) (0:ℂ)
    rw [dist_comm (y l) (x j.val)] at h
    linarith only [h,hClose,hNorm,hτ₁]
  have heU : y (e j).val∈closedBall (0:ℂ) (R+1) :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))) (hBR hMatched)
  have heq : l=(e j).val := by
    by_contra h
    apply hSep
    refine ⟨l,(e j).val,h,hyU,heU,?_⟩
    exact (dist_triangle _ (x j.val) _).trans
      ((add_le_add (show dist (y l) (x j.val)≤τ from by rwa [dist_comm]) (hE j)).trans hSmall)
  rw [← heq]
  exact hi

universe u

def BulkPeriodicPhysicalLeafMatching : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 →
    ∀ W L : ℕ→ℕ,(∀ n,1≤W n) → (∀ n,4≤L n) →
      Tendsto (fun n ↦ W n*L n) atTop atTop →
      Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
      ∀ (I : Type u) [Fintype I],∀ (P : ∀ n,OpenPathPartition (L n)) (e : ∀ n,I≃(P n).Leaf),
        ∀ p : I→Ioi (0:ℝ),
          (∀ i,Tendsto (fun n ↦ ((P n).leafLength (e n i):ℝ)/(L n:ℝ)) atTop (𝓝 (p i:ℝ))) →
          ∀ (z : ℕ→ℂ),(∀ n,z n∈bulk δ) →
            ∀ B : Set ℂ,MeasurableSet B → Bornology.IsBounded B →
              ∀ η : ℝ,0<η →
                let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
                let ε n := poissonLocalizationTolerance (W n) (W n*L n)
                Tendsto (fun n ↦ (matrixLaw (W n) (L n)).real
                  {A | ¬HasPhysicalLeafMatching (P n) (s n) (z n) B (ε n) η A}) atTop (𝓝 0)

set_option maxHeartbeats 2100000 in
theorem bulkPeriodicPhysicalLeafMatching_of_mass_approximation_counts
    (hMass : BulkPeriodicPartitionWindowEigenvectorMass)
    (hNear : BulkPeriodicPartitionLeafSpectrumApproximation)
    (hCounts : BulkPoissonBorelWindowCountVariationLimit matrixLaw bulkMeanDensityLimit)
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z) :
    BulkPeriodicPhysicalLeafMatching.{u} := by
  intro δ hδ hδ' W L hW hL hN hScale I _ P e p hp z hz B hB hBb η hη s ε
  let μ n := matrixLaw (W n) (L n)
  let U n := (fun w : ℂ ↦ (s n:ℂ)*(w-z n)) ⁻¹' B
  have hCard n : Fintype.card (P n).Leaf≤Fintype.card I := (Fintype.card_congr (e n)).ge
  have hMass' := hMass δ hδ hδ' W L hW hL hN hScale P (Fintype.card I) hCard z hz B hB hBb
  obtain ⟨R,hR,hBR⟩ := hBb.subset_ball_lt 0 (0:ℂ)
  obtain ⟨c,hc,hν⟩ := hLower δ hδ hδ'
  have hN₁ n : 1<W n*L n :=
    (by decide : 1<4).trans_le ((hL n).trans (Nat.le_mul_of_pos_left _ (hW n)))
  have hs n : 0<s n := Real.sqrt_pos.mpr (mul_pos (by exact_mod_cast (zero_lt_one.trans (hN₁ n)))
    (hc.trans_le (hν _ (hW n) _ (hz n))))
  apply Metric.tendsto_nhds.mpr
  intro a ha
  obtain ⟨r,hr,hSep⟩ := exists_eventually_unfoldedRingLeaves_separated hCounts hLower hδ hδ'
    W L hW hL hN hScale P e p hp z hz (isClosed_closedBall (x:=(0:ℂ)) (ε:=R+1)).measurableSet
    isBounded_closedBall (show 0<a/4 by positivity)
  let τ := min η (min 1 (r/3))
  have hτ : 0<τ := lt_min hη (lt_min zero_lt_one (by positivity))
  have hτη : τ≤η := min_le_left _ _
  have hτ₁ : τ≤1 := (min_le_right _ _).trans (min_le_left _ _)
  have hτr : τ+τ≤r := by
    have h : τ≤r/3 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  let F n := (partitionUnitEigenvectorsHighMassEvent (W:=W n) (P n) (U n) (ε n))ᶜ
  let G n := (periodicLeafSpectrumNearEvent (W:=W n) (P n) (U n) (τ/s n))ᶜ
  let J n := {A : BandMatrix (W n) (L n) |
    let f := windowState B ((P n).unfoldedRingLeafEigenvalues (s n) (z n) A)
    let g := windowState B (fun j ↦ (s n:ℂ)*(orderedEigenvalues A j-z n))
    let h := windowState B (fun j ↦ (s n:ℂ)*(orderedEigenvalues (cutPeriodicWrap A) j-z n))
    ¬(MatchesWithin τ g f ∧ MatchesWithin τ h f)}
  let V n := unfoldedRingLeafSeparationFailure (W:=W n) (P n) (s n) (z n) (closedBall (0:ℂ) (R+1)) r
  have hF : Tendsto (fun n ↦ (μ n).real (F n)) atTop (𝓝 0) := hMass'
  have hG : Tendsto (fun n ↦ (μ n).real (G n)) atTop (𝓝 0) :=
    hNear δ hδ hδ' W L hW hL hN hScale P (Fintype.card I) hCard z hz B hB hBb τ hτ
  have hJ : Tendsto (fun n ↦ (μ n).real (J n)) atTop (𝓝 0) :=
    tendsto_ringOpenPartitionWindowMatchingFailure_zero hLower hδ hδ' W L P e hW hL hN hScale
      p hp z hz hB hBb hτ
  have hErr : Tendsto (fun n ↦ ((μ n).real (F n)+(μ n).real (G n))+(μ n).real (J n)) atTop (𝓝 0) := by
    simpa only [zero_add] using (hF.add hG).add hJ
  filter_upwards [(tendsto_order.mp hErr).2 (3*a/4) (by positivity),hSep] with n hn hSn
  let Bad := {A : BandMatrix (W n) (L n) | ¬HasPhysicalLeafMatching (P n) (s n) (z n) B (ε n) η A}
  have hSub : Bad⊆((F n∪G n)∪J n)∪V n := by
    intro A hBad
    by_contra hOut
    have hN₀ := not_or.mp hOut
    have hNG := not_or.mp (not_or.mp hN₀.1).1
    have hMatch : MatchesWithin τ
        (windowState B (fun j ↦ (s n:ℂ)*(orderedEigenvalues A j-z n)))
        (windowState B ((P n).unfoldedRingLeafEigenvalues (s n) (z n) A)) :=
      (not_not.mp (show A∉J n from (not_or.mp hN₀.1).2)).1
    have hε : ε n<1/2 := (poissonLocalizationTolerance_pos_lt_half (hW n) (hN₁ n)).2
    obtain ⟨f,hf⟩ := hasPhysicalLeafMatching_of_separation (P n) (hs n) (z n) hBR hε hτ₁ hτr A
      hMatch (not_not.mp hNG.1) (not_not.mp hNG.2) hN₀.2
    apply hBad
    exact ⟨f,fun j ↦ ⟨(hf j).1.trans hτη,(hf j).2⟩⟩
  have hP : (μ n).real Bad≤((μ n).real (F n)+(μ n).real (G n))+(μ n).real (J n)+(μ n).real (V n) := by
    refine (measureReal_mono hSub (measure_ne_top (μ n) _)).trans ((measureReal_union_le _ _).trans ?_)
    exact add_le_add ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)) le_rfl
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
  linarith only [hP,hn,hSn]

end NHBandPoisson
