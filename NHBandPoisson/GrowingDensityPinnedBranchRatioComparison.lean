module

public import NHBandPoisson.GrowingDensityPinnedTableNormalization

/-! The two branch sums can be compared on the same typical tables,
using each branch's own atypical mass. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

theorem abs_growingDensity_sumRatio_sub_le_commonSupport {ι : Type*} [DecidableEq ι]
    (S G : Finset ι) (hG : G⊆S) (d t : ι → ℝ) (c ε τ : ℝ)
    (hd : ∀ x∈S,0≤d x) (ht : ∀ x∈S,0≤t x)
    (hD : 0<∑ x∈S,d x) (hT : 0<∑ x∈S,t x)
    (hε : 0≤ε) (hτ₁ : τ<1)
    (hDtail : (∑ x∈S\G,d x)/(∑ x∈S,d x)≤τ)
    (hTtail : (∑ x∈S\G,t x)/(∑ x∈S,t x)≤τ)
    (hLocal : ∀ x∈G, |d x-c*t x|≤ε*t x) :
    |(∑ x∈S,d x)/(∑ x∈S,t x)-c|≤(ε+|c| * τ)/(1-τ) := by
  let D := ∑ x∈S,d x
  let T := ∑ x∈S,t x
  let DG := ∑ x∈G,d x
  let TG := ∑ x∈G,t x
  let DB := ∑ x∈S\G,d x
  let TB := ∑ x∈S\G,t x
  let u := DB/D
  let v := TB/T
  have hDE : DB+DG=D := Finset.sum_sdiff hG
  have hTE : TB+TG=T := Finset.sum_sdiff hG
  have hDB : 0≤DB := Finset.sum_nonneg fun x hx ↦ hd x (Finset.mem_sdiff.mp hx).1
  have hTB : 0≤TB := Finset.sum_nonneg fun x hx ↦ ht x (Finset.mem_sdiff.mp hx).1
  have hu₀ : 0≤u := div_nonneg hDB hD.le
  have hv₀ : 0≤v := div_nonneg hTB hT.le
  have hu : u≤τ := hDtail
  have hv : v≤τ := hTtail
  have hLocal' : |DG-c*TG|≤ε*TG := by
    unfold DG TG
    rw [Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hLocal)
  have hID : (D/T-c)*(1-u)=(DG-c*TG)/T+c*(u-v) := by
    have hDn : D≠0 := hD.ne'
    have hTn : T≠0 := hT.ne'
    rw [show DG=D-DB by linarith only [hDE],show TG=T-TB by linarith only [hTE]]
    unfold u v
    field_simp [hDn,hTn]
    ring
  have hErr : |(DG-c*TG)/T|≤ε := by
    rw [abs_div,abs_of_pos hT]
    apply (div_le_iff₀ hT).mpr
    exact hLocal'.trans (mul_le_mul_of_nonneg_left (by linarith only [hTE,hTB]) hε)
  have hDiff : |u-v|≤τ := abs_le.mpr ⟨by linarith only [hu₀,hv],by linarith only [hv₀,hu]⟩
  have hB : |D/T-c| * (1-u)≤ε+|c| * τ := by
    rw [← abs_of_nonneg (show 0≤1-u by linarith only [hu,hτ₁]),← abs_mul,hID]
    exact (abs_add_le _ _).trans (add_le_add hErr (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hDiff (abs_nonneg _)))
  change |D/T-c|≤_
  apply (le_div_iff₀ (show 0<1-τ by linarith)).mpr
  exact (mul_le_mul_of_nonneg_left (by linarith only [hu] : 1-τ≤1-u) (abs_nonneg _)).trans hB

def growingDensityPinnedFixedSignBranchRatio {n : ℕ} (W : ℕ) (r : Fin (n+1))
    (κ : OpenPathEdgeAssignment n) (q : ℝ) (y : Fin n → ℝ) (x : KernelFullTable n) : ℝ :=
  let A := growingDensityPinnedTableCapacity W r x.1
  growingDensityPinnedFixedSignRowFactor W r false A q y κ r /
    (growingDensityPinnedReferenceBranchFactor W r true A *
      growingDensityPinnedFixedSignRowFactor W r true A q y κ r)

theorem growingDensityPinnedFixedSignTableWeight_distinguished_eq_ratio {n W : ℕ} (hW : 2≤W)
    (r : Fin (n+1)) (κ : OpenPathEdgeAssignment n) (q : ℝ) (y : Fin n → ℝ) (x : KernelFullTable n)
    (hA : 0<growingDensityPinnedTableCapacity W r x.1 r)
    (hq : 0≤q) (hq' : q≤1) (D : ℝ) (hD : 0≤D) (hy : ∀ e,|y e|≤D) :
    growingDensityPinnedFixedSignTableWeight W r false κ q y x =
      growingDensityPinnedFixedSignBranchRatio W r κ q y x *
        growingDensityPinnedFixedSignTableWeight W r true κ q y x := by
  let A := growingDensityPinnedTableCapacity W r x.1
  let u b := growingDensityPinnedFixedSignRowFactor W r b A q y κ
  let R := growingDensityPinnedReferenceBranchFactor W r true A
  have hR : 0<R := by
    change (0:ℝ)<(A r:ℝ)/((W-1:ℕ):ℝ)
    exact div_pos (Nat.cast_pos.mpr hA) (Nat.cast_pos.mpr (by omega))
  have hU : 0<u true r :=
    (by positivity : 0<Real.exp (-3*D)/3).trans_le
      (growingDensityPinnedFixedSignRowFactor_bounds W r true A q D hq hq' hD y hy κ r).1
  have hRow (i : Fin (n+1)) (hi : i≠r) : u false i=u true i := by
    simp [u,growingDensityPinnedFixedSignRowFactor,growingDensityPinnedReferenceBeta,hi]
  let S := (Finset.univ : Finset (Fin (n+1))).erase r
  have hRest : (∏ i∈S,u false i)=(∏ i∈S,u true i) :=
    Finset.prod_congr rfl fun i hi ↦ hRow i (Finset.ne_of_mem_erase hi)
  let M := ∏ e,growingDensityPinnedFixedSignMarkFactor W r κ x e
  let P := growingDensityPinnedTableReferenceWeight W r q x
  change P*(1*M*(∏ i,u false i))=
    (u false r/(R*u true r))*(P*(R*M*(∏ i,u true i)))
  rw [← Finset.prod_erase_mul Finset.univ (u false) (Finset.mem_univ r),
    ← Finset.prod_erase_mul Finset.univ (u true) (Finset.mem_univ r)]
  change P*(1*M*((∏ i∈S,u false i)*u false r)) =
    (u false r/(R*u true r))*(P*(R*M*((∏ i∈S,u true i)*u true r)))
  rw [hRest]
  field_simp [hR.ne',hU.ne']

def growingDensityPinnedFixedTableBranchMass {n : ℕ} (W : ℕ) (r : Fin (n+1))
    (transverse : Bool) (q : ℝ) (y : Fin n → ℝ) (x : KernelFullTable n) : ℝ :=
  ∑ κ : OpenPathEdgeAssignment n,growingDensityPinnedFixedSignTableWeight W r transverse κ q y x

def growingDensityPinnedTableBranchSum {n : ℕ} (W : ℕ) (r : Fin (n+1))
    (transverse : Bool) (q : ℝ) (y : Fin n → ℝ) : ℝ :=
  ∑ x∈growingDensityPinnedFeasibleTables W r,growingDensityPinnedFixedTableBranchMass W r transverse q y x

theorem abs_growingDensityPinnedTableBranchRatio_sub_le_commonTypical
    {n W : ℕ} (hW : 2≤W) (r : Fin (n+1)) (q δ D : ℝ) (hq : 0≤q) (hδ : 0<δ)
    (hq' : q≤1-δ) (hδW : 12≤δ*(W:ℝ)) (hD : 0≤D) (y : Fin n → ℝ) (hy : ∀ e,|y e|≤D)
    (G : Finset (KernelFullTable n)) (hG : G⊆growingDensityPinnedFeasibleTables W r)
    (c ε τ : ℝ) (hε : 0≤ε) (hτ : τ<1)
    (hTail : ∀ b (κ : OpenPathEdgeAssignment n),
      (∑ x∈growingDensityPinnedFeasibleTables W r\G,
        growingDensityPinnedFixedSignTableProbability W r b κ q y x)≤τ)
    (hLocal : ∀ x∈G, |growingDensityPinnedFixedTableBranchMass W r false q y x -
      c*growingDensityPinnedFixedTableBranchMass W r true q y x|≤
        ε*growingDensityPinnedFixedTableBranchMass W r true q y x) :
    |growingDensityPinnedTableBranchSum W r false q y /
      growingDensityPinnedTableBranchSum W r true q y-c|≤(ε+|c| * τ)/(1-τ) := by
  classical
  let S := growingDensityPinnedFeasibleTables W r
  let Z b κ := growingDensityPinnedFixedSignTableNormalizer W r b κ q y
  let p b κ := growingDensityPinnedFixedSignTableProbability W r b κ q y
  let w b κ := growingDensityPinnedFixedSignTableWeight W r b κ q y
  let M b := growingDensityPinnedFixedTableBranchMass W r b q y
  have hZ b κ : 0<Z b κ := by
    have h := growingDensityPinnedFixedSignTableNormalizer_lower hW r b κ q δ D hq hδ hq' hδW hD y hy
    exact (by unfold growingDensityPinnedFixedSignNormalizerLower; positivity :
      0<growingDensityPinnedFixedSignNormalizerLower W n δ D).trans_le h
  have hM (b : Bool) (x : KernelFullTable n) (hx : x∈S) : 0≤M b x := by
    unfold M growingDensityPinnedFixedTableBranchMass
    apply Finset.sum_nonneg
    intro κ _
    have hp := (growingDensityPinnedFixedSignTableProbability_bounds hW r b κ q δ D
      hq hδ hq' hδW hD y hy x hx).1
    change 0≤w b κ x/Z b κ at hp
    simpa only [zero_mul] using (le_div_iff₀ (hZ b κ)).mp hp
  have hSum (b : Bool) : (∑ x∈S,M b x)=∑ κ,Z b κ := by
    unfold M growingDensityPinnedFixedTableBranchMass Z growingDensityPinnedFixedSignTableNormalizer
    exact Finset.sum_comm
  have hP (b : Bool) : 0<∑ x∈S,M b x := by
    rw [hSum]
    exact (hZ b (kernelBalancedOrientation n)).trans_le
      (Finset.single_le_sum (fun κ _ ↦ (hZ b κ).le) (Finset.mem_univ _))
  have hBad (b : Bool) : (∑ x∈S\G,M b x)/(∑ x∈S,M b x)≤τ := by
    apply (div_le_iff₀ (hP b)).mpr
    rw [hSum,Finset.mul_sum]
    unfold M growingDensityPinnedFixedTableBranchMass
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro κ _
    have h := hTail b κ
    change (∑ x∈S\G,p b κ x)≤τ at h
    have hS : (∑ x∈S\G,p b κ x)=(∑ x∈S\G,w b κ x)/Z b κ :=
      (Finset.sum_div _ _ _).symm
    rw [hS] at h
    exact (div_le_iff₀ (hZ b κ)).mp h
  exact abs_growingDensity_sumRatio_sub_le_commonSupport S G hG (M false) (M true) c ε τ
    (hM false) (hM true) (hP false) (hP true) hε hτ (hBad false) (hBad true) hLocal

end NHBandPoisson
