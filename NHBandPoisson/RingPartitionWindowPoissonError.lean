module

public import NHBandPoisson.PartitionWindowMomentBounds

/-! Finite Poisson error for the periodic Gaussian band matrix.
The cut enters twice, in the comparison of counts and in the rates
of the independent path approximation. -/

@[expose] public section

open MeasureTheory Metric Set
open scoped BigOperators NNReal

namespace NHBandPoisson.OpenPathPartition

variable {I : Type*} [Fintype I] {W L : ℕ}

/-- The expected absolute discrepancy in one window under the
coupling of the periodic ring and the partition into ordinary paths. -/
noncomputable def ringLeafWindowCountGap (P : OpenPathPartition L) (W : ℕ)
    (s : ℝ) (z : ℂ) (B : Set ℂ) : ℝ :=
  ∫ A : BandMatrix W L,|(scaledBandWindowCount s z B A:ℝ)-
    (P.unfoldedRingLeafWindowCountVector s z (fun _ : Unit ↦ B) A ():ℝ)| ∂matrixLaw W L

omit [Fintype I] in
theorem ringLeafWindowCountGap_eq (P : OpenPathPartition L) (W : ℕ)
    (s : ℝ) (z : ℂ) (B : I→Set ℂ) (i : I) :
    P.ringLeafWindowCountGap W s z (B i)=
      ∫ A : BandMatrix W L,|(scaledBandWindowCount s z (B i) A:ℝ)-
        (P.unfoldedRingLeafWindowCountVector s z B A i:ℝ)| ∂matrixLaw W L := rfl

set_option maxHeartbeats 1200000 in
/-- A bound for each count event in terms of the two path moment errors,
the mean errors of the periodic ring, and the expected cut gaps. -/
theorem abs_ringWindowCountLaw_sub_targetPoisson_le_of_moments
    (P : OpenPathPartition L) (W : ℕ) (s : ℝ) (z : ℂ)
    {B : I→Set ℂ} (hB : ∀ i,MeasurableSet (B i))
    (hDis : Pairwise (fun i j ↦ Disjoint (B i) (B j)))
    (ν : I→ℝ≥0) (S : Set (I→ℕ)) :
    let μ (l : P.Leaf) := openMatrixLaw W (P.leafLength l)
    let U := ⋃ i,B i
    |(scaledBandWindowCountVectorLaw (matrixLaw W L) s z B).real S-
      (poissonCountVectorLaw ν).real S|≤
        2*(∑ i,P.ringLeafWindowCountGap W s z (B i))+
        (∑ l,(∫ A,(scaledBandWindowCount s z U A:ℝ) ∂μ l)^2)+
        2*(∑ l,∫ A,multipleHitCount (scaledBandWindowCount s z U A:ℝ) ∂μ l)+
        ∑ i,|(∫ A : BandMatrix W L,(scaledBandWindowCount s z (B i) A:ℝ) ∂matrixLaw W L)-(ν i:ℝ)| := by
  intro μ U
  let τ := matrixLaw W L
  let F (A : BandMatrix W L) (i : I) := scaledBandWindowCount s z (B i) A
  let G := P.unfoldedRingLeafWindowCountVector (W:=W) s z B
  let d (i : I) := P.ringLeafWindowCountGap W s z (B i)
  let a (i : I) := |(∫ A,(F A i:ℝ) ∂τ)-(ν i:ℝ)|
  let b (l : P.Leaf) := (∫ A,(scaledBandWindowCount s z U A:ℝ) ∂μ l)^2
  let m (l : P.Leaf) := ∫ A,multipleHitCount (scaledBandWindowCount s z U A:ℝ) ∂μ l
  have hF : Measurable F := measurable_scaledBandWindowCountVector s z hB
  have hG : Measurable G := P.measurable_unfoldedRingLeafWindowCountVector W s z hB
  have hFI (i : I) : Integrable (fun A ↦ (F A i:ℝ)) τ :=
    integrable_scaledBandWindowCount_real _ _ _ (hB i)
  have hGI (i : I) : Integrable (fun A ↦ (G A i:ℝ)) τ :=
    P.integrable_unfoldedRingLeafWindowCountVector_real W s z hB i
  have hGap (i : I) : (∫ A,|(F A i:ℝ)-(G A i:ℝ)| ∂τ)=d i :=
    (P.ringLeafWindowCountGap_eq W s z B i).symm
  have h₁ : |(τ.map F).real S-(τ.map G).real S|≤∑ i,d i := by
    simp_rw [← hGap]
    exact abs_measureReal_map_countVector_sub_le_sum τ hF hG
      (fun i ↦ ((hFI i).sub (hGI i)).abs) S.to_countable.measurableSet
  have hCoord (i : I) :
      |(∑ l,∫ A,(scaledBandWindowCount s z (B i) A:ℝ) ∂μ l)-(ν i:ℝ)|≤d i+a i := by
    have he : (∑ l,∫ A,(scaledBandWindowCount s z (B i) A:ℝ) ∂μ l)=
        ∫ A,(G A i:ℝ) ∂τ :=
      (P.integral_unfoldedRingLeafWindowCountVector_eq_sum W s z hB i).symm
    have hErr : |(∫ A,(G A i:ℝ) ∂τ)-(∫ A,(F A i:ℝ) ∂τ)|≤d i := by
      rw [abs_sub_comm,← integral_sub (hFI i) (hGI i),← hGap]
      exact abs_integral_le_integral_abs
    rw [he]
    exact (abs_sub_le _ (∫ A,(F A i:ℝ) ∂τ) _).trans (add_le_add hErr le_rfl)
  have h₂ : |(τ.map G).real S-(poissonCountVectorLaw ν).real S|≤
      (∑ l,b l)+2*(∑ l,m l)+(∑ i,d i)+(∑ i,a i) := by
    have h := P.abs_unfoldedRingLeafWindowCountLaw_sub_targetPoisson_le_of_moments W s z hB hDis ν S
    change _≤(∑ l,b l)+2*(∑ l,m l)+
      ∑ i,|(∑ l,∫ A,(scaledBandWindowCount s z (B i) A:ℝ) ∂μ l)-(ν i:ℝ)| at h
    have he := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset I)) ↦ hCoord i
    rw [Finset.sum_add_distrib] at he
    linarith only [h,he]
  change |(τ.map F).real S-(poissonCountVectorLaw ν).real S|≤
    2*(∑ i,d i)+(∑ l,b l)+2*(∑ l,m l)+(∑ i,a i)
  linarith only [abs_sub_le ((τ.map F).real S) ((τ.map G).real S) ((poissonCountVectorLaw ν).real S),h₁,h₂]

set_option maxHeartbeats 1250000 in
/-- An explicit bound for the periodic count-vector Poisson error in
disjoint windows contained in a disk of radius `R`. -/
theorem abs_ringWindowCountLaw_sub_targetPoisson_le
    {δ c C D : ℝ} (hc : 0<c) (hC : 0≤C) (hD : 0≤D)
    {M : ℕ} (hOpen : OpenBulkDensityUpper δ C M) (hHits : OpenDiskMultipleHitBound δ D M)
    (P : OpenPathPartition L) (hW : 0<W) (hL : 0<L)
    {k : ℕ} (hM : M≤k) (hk : 0<k) (hP : P.minimumLength k)
    (hSizes : ∀ l : P.Leaf,P.leafLength l≤2*k)
    {s : ℝ} (hs : 0<s) (hSN : c*((W*L:ℕ):ℝ)≤s^2)
    {z : ℂ} {R : ℝ} (hR : 0<R) (hBall : ball z (R/s)⊆bulk (δ/2))
    {B : I→Set ℂ} (hB : ∀ i,MeasurableSet (B i))
    (hBR : ∀ i,B i⊆ball (0:ℂ) R) (hDis : Pairwise (fun i j ↦ Disjoint (B i) (B j)))
    (ν : I→ℝ≥0) (S : Set (I→ℕ)) :
    let N : ℝ := ((W*L:ℕ):ℝ)
    let q := (W:ℝ)*(k:ℝ)/N
    let area := Real.pi*R^2/c
    let χ := Real.sqrt ((R/Real.sqrt c)*(Real.sqrt (2*q)*Real.log (2*N)))
    |(scaledBandWindowCountVectorLaw (matrixLaw W L) s z B).real S-
      (poissonCountVectorLaw ν).real S|≤
      2*(∑ i,P.ringLeafWindowCountGap W s z (B i))+2*(C*area)^2*q+2*D*area*χ+
      ∑ i,|(∫ A : BandMatrix W L,(scaledBandWindowCount s z (B i) A:ℝ) ∂matrixLaw W L)-(ν i:ℝ)| := by
  intro N q area χ
  let μ (l : P.Leaf) := openMatrixLaw W (P.leafLength l)
  let U := ⋃ i,B i
  have hU : MeasurableSet U := MeasurableSet.iUnion hB
  have hUR : U⊆ball (0:ℂ) R := iUnion_subset hBR
  obtain ⟨hMean,hMulti⟩ := poisson_pathDiskMoments_le hc hC hD hOpen hHits hW hL P
    hM hk hP hSizes hs hSN hR hBall
  have hb : (∑ l,(∫ A,(scaledBandWindowCount s z U A:ℝ) ∂μ l)^2)≤2*(C*area)^2*q := by
    refine le_trans ?_ hMean
    apply Finset.sum_le_sum
    intro l _
    exact pow_le_pow_left₀ (integral_nonneg (fun _ ↦ Nat.cast_nonneg _))
      (integral_scaledBandWindowCount_le_expectedOpenUnfoldedDiskCount s z hU hUR) 2
  have hm : (∑ l,∫ A,multipleHitCount (scaledBandWindowCount s z U A:ℝ) ∂μ l)≤D*area*χ :=
    (Finset.sum_le_sum fun _ _ ↦
      integral_scaledBandWindowMultipleHit_le_expectedOpenDiskMultipleHit hs z hU hUR).trans hMulti
  have h := P.abs_ringWindowCountLaw_sub_targetPoisson_le_of_moments W s z hB hDis ν S
  dsimp only at h
  linarith only [h,hb,hm]

end NHBandPoisson.OpenPathPartition
