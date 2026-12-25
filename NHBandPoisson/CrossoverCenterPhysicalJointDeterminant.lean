module

public import NHBandPoisson.CrossoverCenterPhysicalJointQuadratic
public import NHBandPoisson.CrossoverCenterPhysicalJointRemainder

/-! The actual joint center determinant, divided by its flat value,
has a limit once its compact winding sign is removed. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology Matrix.Norms.L2Operator Kronecker

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "G[" k "]" => ComplexUnitary (Fin (k+1))
local notation "M[" k "]" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "P[" k "]" => Matrix (Fin (k+1)×Fin (k+1)) (Fin (k+1)×Fin (k+1)) ℂ
local notation "X[" k "]" => HermitianMatrixCoordinates (k+1)
local notation "V[" k "," l "]" => (J[l]×(Fin (k+1)×Fin (k+1))→ℝ)
local notation "Pair[" l "," k "]" => (Fin l→X[k])×(J[l]→X[k])

def crossoverCenterPhysicalEdgeRatio {l k : ℕ} (x : J[l]→X[k]) (Y : J[l]→M[k]) : ℂ :=
  let A := ginibreFlatAugmentedSiteEdge (l+1) 0 ⊗ₖ (1:P[k])
  let D := crossoverLocalGaugedAugmented (crossoverCenterPhysicalBackward x) (crossoverCenterPhysicalForward x)
    (fun _ ↦ 1) (crossoverCenterPhysicalAngular Y) 0
  D.det/A.det

def crossoverCenterPhysicalEdgeRatioPhaseRemoved {k l : ℕ} (x : J[l]→X[k]) (Y : J[l]→M[k]) : ℂ :=
  crossoverCenterPhysicalEdgeRatio x Y /
    Complex.exp ((((k+1:ℕ):ℂ)/2)*(-Complex.I)*(∑ i,(Y i).trace))

set_option maxHeartbeats 8600000 in
theorem tendsto_measureReal_crossoverCenterPhysicalEdgeRatio_signed
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)] (μ : ∀ n,Measure (Ω n)) [∀ n,IsFiniteMeasure (μ n)]
    (k : ℕ) (l : ℕ→ℕ) (hl : Tendsto l atTop atTop)
    (x : ∀ n,Ω n→Pair[l n,k]) (Z : ∀ n,Ω n→V[k,l n])
    (S : ℕ→ℝ) (hS₀ : ∀ n,0≤S n) (hS : Tendsto S atTop (𝓝 0)) (c : ℂ) :
    let Y n (ω : Ω n) := ginibreCyclicCoordinateMatrix (Z n ω)
    let r n (ω : Ω n) := crossoverCenterJointChartSize (Y n ω) (x n ω)
    let X n (ω : Ω n) := ginibreFrameCloseCoordinates (x n ω).1
    Tendsto (fun n ↦ (μ n).real {ω | ∃ i,S n<r n ω i}) atTop (𝓝 0) →
    (∀ b>0, Tendsto (fun n ↦ (μ n).real {ω | b<S n*∑ i,(r n ω i)^2}) atTop (𝓝 0)) →
    (∀ b>0, Tendsto (fun n ↦ (μ n).real {ω | b<‖crossoverCenterPhysicalTraceLogQuadratic
      (X n ω) (Y n ω)-c‖}) atTop (𝓝 0)) →
    ∀ e>0, Tendsto (fun n ↦ (μ n).real {ω |
      ∃ hZ : ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements (Z n ω))=1,
        e<‖crossoverCenterPhysicalEdgeRatio (X n ω) (Y n ω)-
          (-1:ℂ)^(((k+1:ℕ):ℤ)*crossoverSourceCircleLoopWinding
            (crossoverSourceCompactDecodedTraceLoop (Z n ω) hZ))*Complex.exp c‖}) atTop (𝓝 0) := by
  intro Y r X hClip hRem hQ e he
  obtain ⟨C,δ,hC,hδ,H⟩ := exists_crossoverCenterPhysicalSignedDeterminant_quadratic_error k
  obtain ⟨s,hs,hExp⟩ := Metric.continuousAt_iff.mp Complex.continuous_exp.continuousAt e he
  have hC₁ : 0<C+1 := by linarith
  let A n : Set (Ω n) := {ω | ∃ i,S n<r n ω i}
  let B n : Set (Ω n) := {ω | s/3/(C+1)<S n*∑ i,(r n ω i)^2}
  let D n : Set (Ω n) := {ω | s/3<‖crossoverCenterPhysicalTraceLogQuadratic (X n ω) (Y n ω)-c‖}
  have hA : Tendsto (fun n ↦ (μ n).real (A n)) atTop (𝓝 0) := hClip
  have hB : Tendsto (fun n ↦ (μ n).real (B n)) atTop (𝓝 0) := hRem _ (by positivity)
  have hD : Tendsto (fun n ↦ (μ n).real (D n)) atTop (𝓝 0) := hQ _ (by positivity)
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ (by simpa only [add_zero] using (hA.add hB).add hD)
  filter_upwards [hl.eventually_ge_atTop 2,hS.eventually_le_const hδ] with n hn hSn
  calc
    _ ≤ (μ n).real ((A n∪B n)∪D n) := by
      refine measureReal_mono ?_
      rintro ω ⟨hZ,hw⟩
      by_contra hOut
      have hGood (i : J[l n]) : r n ω i≤S n := le_of_not_gt fun h ↦
        hOut (Or.inl (Or.inl ⟨i,h⟩))
      have hE : S n*∑ i,(r n ω i)^2≤s/3/(C+1) := le_of_not_gt fun h ↦ hOut (Or.inl (Or.inr h))
      have hQ' : ‖crossoverCenterPhysicalTraceLogQuadratic (X n ω) (Y n ω)-c‖≤s/3 :=
        le_of_not_gt fun h ↦ hOut (Or.inr h)
      have hb (i : J[l n]) := crossoverCenterJointChartSize_bounds (Y n ω) (x n ω) i
      have hX : ginibreOrderedFinProduct (ginibreFrameTriangularUnit ∘ X n ω)=1 :=
        ginibreFrameCloseCoordinates_product_eq_one (x n ω).1
      obtain ⟨z,hz,hErr⟩ := H (l n) (by omega) (X n ω) (Z n ω) hZ hX (r n ω) (hS₀ n) hSn
        (fun i ↦ ⟨(hb i).1,hGood i⟩) (fun i ↦ (hb i).2.1) (fun i ↦ (hb i).2.2.1)
        (fun i ↦ (hb i).2.2.2.1) (fun i ↦ (hb i).2.2.2.2)
      have hSmall : ‖z-c‖<s := by
        let Q := crossoverCenterPhysicalTraceLogQuadratic (X n ω) (Y n ω)
        have hErr' : ‖z-Q‖≤s/3 := by
          refine hErr.trans ?_
          have h₀ : 0≤S n*∑ i,(r n ω i)^2 :=
            mul_nonneg (hS₀ n) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          have h := (le_div_iff₀ hC₁).mp hE
          nlinarith only [h,h₀]
        rw [show z-c=(z-Q)+(Q-c) by abel]
        have h := (norm_add_le (z-Q) (Q-c)).trans (add_le_add hErr' hQ')
        linarith
      have hClose : ‖Complex.exp z-Complex.exp c‖<e := by
        simpa only [dist_eq_norm] using hExp (show dist z c<s by simpa only [dist_eq_norm] using hSmall)
      let G := ginibreFlatAugmentedSiteEdge (l n+1) 0
      let K := G ⊗ₖ (1:P[k])
      let q := ((k+1:ℕ):ℤ)*crossoverSourceCircleLoopWinding (crossoverSourceCompactDecodedTraceLoop (Z n ω) hZ)
      have hK : K.det≠0 := by
        have hG : IsUnit G.det := (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le
          (l n) 0 (by norm_num : (0:ℝ)<1) (by simp)).1
        exact (ginibreKronecker_one_det_inv G hG).1.ne_zero
      have hRatio : crossoverCenterPhysicalEdgeRatio (X n ω) (Y n ω)=(-1:ℂ)^q*Complex.exp z := by
        unfold crossoverCenterPhysicalEdgeRatio
        have h := hz
        change _=K.det*(-1:ℂ)^q*Complex.exp z at h
        change _/K.det=_
        rw [h]
        field_simp [hK]
      change e<‖crossoverCenterPhysicalEdgeRatio (X n ω) (Y n ω)-(-1:ℂ)^q*Complex.exp c‖ at hw
      rw [hRatio,← mul_sub,norm_mul,norm_zpow,norm_neg,norm_one,_root_.one_zpow,one_mul] at hw
      exact hw.not_ge hClose.le
    _ ≤ (μ n).real (A n)+(μ n).real (B n)+(μ n).real (D n) := by
      refine (measureReal_union_le _ _).trans ?_
      exact add_le_add (measureReal_union_le _ _) le_rfl

end NHBandPoisson
