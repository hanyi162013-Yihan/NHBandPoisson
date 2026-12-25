module

public import NHBandPoisson.GinibreIntervalWeightNorm
public import NHBandPoisson.GinibreIntervalColumnScore

/-! Taking logarithms and summing over disjoint intervals gives the
rank recursion for normalized shear and diagonal excursions. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {L k : ℕ}
local notation "I" => Fin k
local notation "J" => Fin L
local notation "M" => Matrix I I ℂ
local notation "U" => Mˣ
local notation "V" => I → ℂ
local notation "T" => GinibreLineInterval L

def ginibreFrameRowIntervalTransferLog (B : J → U) (d : J → ℝ) (η : J → V) (s : T) : ℝ :=
  Real.log (ginibreMatrixTransferSize
    (ginibreLineIntervalProduct (fun i ↦ ginibreFrameRow (B i) (d i) (η i)) s))

theorem ginibreFrameRow_lineIntervalProduct (B : J → U) (d : J → ℝ) (η : J → V) (s : T) :
    let A := ginibreFrameRowPrefixWeight B d
    let R := ginibreFrameRowPrefixWeightInverse B d (ginibreLineIntervalLeftSite s)
    let l := s.val.1.val
    let r := s.val.2.val
    let hr := Nat.le_of_lt_succ s.val.2.isLt
    ginibreLineIntervalProduct (fun i ↦ ginibreFrameRow (B i) (d i) (η i)) s =
      ginibreFrameRow (ginibreLineIntervalProduct B s) (∑ i, ginibreIntervalSlice d l r hr i)
        ((∑ i∈ginibreLineIntervalSites s, η i ᵥ* A i) ᵥ* R) := by
  intro A R l r hr
  have hL : l<L := (ginibreLineIntervalLeftSite s).isLt
  unfold ginibreLineIntervalProduct
  rw [ginibreFrameRow_interval_ordered_product B d η hL hr]
  have hU := sum_ginibreIntervalSlice_eq_cutInterval (fun i ↦ η i ᵥ* A i) (l:=l) hr
  change (∑ i : Fin (r-l), η (ginibreIntervalSite hr i) ᵥ* A (ginibreIntervalSite hr i)) =
    ∑ i∈ginibreLineIntervalSites s, η i ᵥ* A i at hU
  rw [hU]
  rfl

theorem exists_ginibreFrameRowIntervalTransferLog_le (hk : 0<k)
    (B : J → U) (d : J → ℝ) (η : J → V) (s : T) :
    let A := ginibreFrameRowPrefixWeight B d
    let R := ginibreFrameRowPrefixWeightInverse B d (ginibreLineIntervalLeftSite s)
    let D := ginibreCutIntervalExcursion (ginibreLineIntervalScalarCoordinates d) (ginibreLineIntervalSites s)
    let P := ginibreLineIntervalPrefixMaximum (ginibreFrameIntervalTransferLog B) s
    ∃ j : I, ginibreFrameRowIntervalTransferLog B d η s≤
      ginibreFrameIntervalTransferLog B s+2*D+P+
        ((k+1:ℝ)*Real.sqrt (k:ℝ))*
          ginibreComplexIntervalScore A (ginibreLineIntervalSites s) (fun i ↦ star (η i)) (fun a ↦ R a j) := by
  intro A R D P
  let r := s.val.2.val
  let l := s.val.1.val
  have hr : r≤L := Nat.le_of_lt_succ s.val.2.isLt
  let d₀ := ∑ i, ginibreIntervalSlice d l r hr i
  let u := (∑ i∈ginibreLineIntervalSites s, η i ᵥ* A i) ᵥ* R
  have hProd : ginibreLineIntervalProduct (fun i ↦ ginibreFrameRow (B i) (d i) (η i)) s =
      ginibreFrameRow (ginibreLineIntervalProduct B s) d₀ u :=
    ginibreFrameRow_lineIntervalProduct B d η s
  have hd : |d₀|≤D := abs_sum_ginibreLineIntervalSlice_le_excursion d s (le_refl r)
  have hD := (abs_nonneg _).trans hd
  have hP := ginibreFrameIntervalTransferPrefixMaximum_nonneg B s
  obtain ⟨j,hj⟩ := exists_ginibreComplexIntervalShear_norm_le hk A R (ginibreLineIntervalSites s) η
    (show 0≤Real.sqrt (k:ℝ)*Real.exp (D+P) by positivity)
    (fun i hi b ↦ norm_ginibreFrameIntervalWeight_column_le B d s i hi b)
  let S := ginibreComplexIntervalScore A (ginibreLineIntervalSites s) (fun i ↦ star (η i)) (fun a ↦ R a j)
  have hS : 0≤S := ginibreComplexIntervalScore_nonneg _ _ _ _
  have hQ : ‖u‖≤Real.sqrt (k:ℝ)*S*Real.exp (D+P) :=
    hj.trans_eq (by change Real.sqrt (k:ℝ)*Real.exp (D+P)*S=_; ring)
  refine ⟨j,?_⟩
  unfold ginibreFrameRowIntervalTransferLog
  rw [hProd]
  have h := ginibreFrameRow_log_transferSize_weighted_le (ginibreLineIntervalProduct B s) d₀ u
    hD hP hS (Real.sqrt_nonneg _) hd hQ
  simpa only [ginibreFrameIntervalTransferLog,mul_assoc] using h

theorem ginibreFrameDisjointIntervalTransferRankRecursion (hk : 0<k)
    (B : J → U) (d : J → ℝ) (η : J → V) (j : ℕ) :
    let A := ginibreFrameRowPrefixWeight B d
    let F := ginibreDisjointIntervalSumMaximum j (ginibreFrameIntervalTransferLog B)
    let Y := ginibreLineIntervalScalarCoordinates d
    let Z := ginibreSiteComplexRealification (fun i ↦ star (η i))
    let D := ginibreLinearSupport (ginibreDisjointIntervalVectors
      (fun _ : J ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) (ginibreCutIntervals L) j) Y
    let G := ginibreLinearSupport (ginibreDisjointIntervalVectors
      (ginibreComplexIntervalWeights A) (ginibreCutIntervals L) j) Z
    ginibreDisjointIntervalSumMaximum j (ginibreFrameRowIntervalTransferLog B d η)≤
      2*F+2*D+((k+1:ℝ)*Real.sqrt (k:ℝ))*G := by
  intro A F Y Z D G
  classical
  apply Finset.sup'_le
  intro ss hss
  let R (s : T) := ginibreFrameRowPrefixWeightInverse B d (ginibreLineIntervalLeftSite s)
  let D₀ (s : T) := ginibreCutIntervalExcursion Y (ginibreLineIntervalSites s)
  let P (s : T) := ginibreLineIntervalPrefixMaximum (ginibreFrameIntervalTransferLog B) s
  let C := ((k+1:ℝ)*Real.sqrt (k:ℝ))
  have h (s : T) : ∃ b : I, ginibreFrameRowIntervalTransferLog B d η s≤
      ginibreFrameIntervalTransferLog B s+2*D₀ s+P s+C*
        ginibreComplexIntervalScore A (ginibreLineIntervalSites s) (fun i ↦ star (η i)) (fun a ↦ R s a b) :=
    exists_ginibreFrameRowIntervalTransferLog_le hk B d η s
  choose b hb using h
  let es := ss.image ginibreLineIntervalSites
  obtain ⟨hInj,hE,hMem,hEs⟩ := ginibreDisjointLineIntervalFamilies_sites hss
  have hD₀ : (∑ s∈ss, D₀ s)≤D := by
    have h := sum_ginibreCutIntervalExcursion_le_support Y es j hE hMem hEs
    change (∑ s∈ss.image ginibreLineIntervalSites, ginibreCutIntervalExcursion Y s)≤D at h
    rw [Finset.sum_image hInj] at h
    exact h
  let f (a : (ss:Set T)) := ginibreLineIntervalSites a.val
  let g (a : (ss:Set T)) (i : I) := R a.val i (b a.val)
  let v := Function.extend f g (fun _ ↦ 0)
  have hf : Function.Injective f := fun a c he ↦ Subtype.ext (hInj a.property c.property he)
  have hv (s : T) (hs : s∈ss) : v (ginibreLineIntervalSites s)=(fun i ↦ R s i (b s)) :=
    hf.extend_apply g (fun _ ↦ 0) ⟨s,hs⟩
  let S (s : T) := ginibreComplexIntervalScore A (ginibreLineIntervalSites s)
    (fun i ↦ star (η i)) (fun i ↦ R s i (b s))
  have hS : (∑ s∈ss, S s)≤G := by
    have h := sum_ginibreComplexIntervalReadout_le_support A j es hE hMem hEs (fun i ↦ star (η i)) v
    change (∑ s∈ss.image ginibreLineIntervalSites,
      ginibreComplexIntervalScore A s (fun i ↦ star (η i)) (v s))≤G at h
    rw [Finset.sum_image hInj] at h
    refine le_trans (le_of_eq ?_) h
    apply Finset.sum_congr rfl
    intro a ha
    rw [hv a ha]
  have hF := sum_le_ginibreDisjointIntervalSumMaximum (ginibreFrameIntervalTransferLog B) ss hss
  have hP := sum_ginibreLineIntervalPrefixMaximum_le (ginibreFrameIntervalTransferLog B) ss hss
  have hB := Finset.sum_le_sum (fun s (_ : s∈ss) ↦ hb s)
  change (∑ s∈ss, ginibreFrameRowIntervalTransferLog B d η s)≤2*F+2*D+C*G
  refine hB.trans ?_
  change (∑ s∈ss, (ginibreFrameIntervalTransferLog B s+2*D₀ s+P s+C*S s))≤_
  simp only [Finset.sum_add_distrib,← Finset.mul_sum]
  have hCS := mul_le_mul_of_nonneg_left hS (show 0≤C by unfold C; positivity)
  linarith only [hF,hP,mul_le_mul_of_nonneg_left hD₀ (show 0≤(2:ℝ) by norm_num),hCS]

end NHBandPoisson
