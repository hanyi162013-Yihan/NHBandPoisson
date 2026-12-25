module

public import NHBandPoisson.GinibreRingLocalAugmented
public import NHBandPoisson.GinibreCompressionReindex

/-! Uniform inverse bounds for the gauged site-edge operator, using its
flat inverse and finite bandwidth. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "Flavor" => Fin k
local notation "I" => (J × (Flavor × Flavor))
local notation "M" => Matrix Flavor Flavor ℂ
local notation "A" => Matrix (I ⊕ I) (I ⊕ I) ℂ
local notation "U" => ComplexUnitary Flavor

def ginibreRingGaugedAugmentedFlat (l k : ℕ) (a : ℂ) :
    Matrix ((Fin (l+1) × (Fin k × Fin k)) ⊕ (Fin (l+1) × (Fin k × Fin k)))
      ((Fin (l+1) × (Fin k × Fin k)) ⊕ (Fin (l+1) × (Fin k × Fin k))) ℂ :=
  ginibreRingGaugedAugmented (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ ((1-‖a‖^2:ℝ):ℂ) • 1) (fun _ ↦ 1) a

private theorem ginibre_inv_submatrix_equiv {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (C : Matrix X X ℂ) (e : Y ≃ X)
    (hC : IsUnit C.det) :
    (C.submatrix e e)⁻¹=C⁻¹.submatrix e e := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.submatrix_mul_equiv C C⁻¹ e e e,Matrix.mul_nonsing_inv _ hC,
    Matrix.submatrix_one_equiv]

theorem isUnit_det_and_l2_norm_ginibreRingGaugedAugmentedFlat (a : ℂ) {δ : ℝ}
    (hδ : 0<δ) (ha : δ≤1-‖a‖^2) :
    let A₀ := ginibreRingGaugedAugmentedFlat l k a
    IsUnit A₀.det ∧ ‖A₀‖≤3 ∧ ‖A₀⁻¹‖≤(2+(2/3)*δ⁻¹)^2*(δ⁻¹+9/2) := by
  intro A₀
  let e := ginibreRingAugmentedTensorEquiv l k
  let B := ginibreFlatAugmentedSiteEdge (l+1) a
  have hEq : A₀.submatrix e e=B ⊗ₖ (1:Matrix (Flavor × Flavor) (Flavor × Flavor) ℂ) :=
    ginibreRingGaugedAugmented_flat a (1:U)
  obtain ⟨hB,hInv⟩ := isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le l a hδ ha
  obtain ⟨hU,hI⟩ := ginibreKronecker_one_det_inv (F:=Flavor × Flavor) B hB
  have hA₀ : IsUnit A₀.det := by
    rw [← Matrix.det_submatrix_equiv_self e A₀,hEq]
    exact hU
  refine ⟨hA₀,?_,?_⟩
  · rw [← ginibreL2OperatorNorm_submatrix_equiv A₀ e,hEq]
    exact (l2_norm_ginibreKronecker_one_le B).trans
      (l2_norm_ginibreFlatAugmentedSiteEdge_le l a (by linarith))
  · rw [← ginibreL2OperatorNorm_submatrix_equiv A₀⁻¹ e,← ginibre_inv_submatrix_equiv A₀ e hA₀,hEq,hI]
    exact (l2_norm_ginibreKronecker_one_le B⁻¹).trans hInv

set_option maxHeartbeats 2600000 in
theorem exists_ginibreRingGaugedAugmented_inverse_of_entry_near (k : ℕ) (hk : 0<k) {δ : ℝ} (hδ : 0<δ) :
    ∃ ε K : ℝ, 0<ε ∧ 1≤K ∧ ∀ l : ℕ, ∀ a : ℂ, δ≤1-‖a‖^2 →
      ∀ (g h R : Fin (l+1) → Matrix (Fin k) (Fin k) ℂ)
        (u : Fin (l+1) → ComplexUnitary (Fin k)),
      let A₀ := ginibreRingGaugedAugmentedFlat l k a
      let T := ginibreRingGaugedAugmented g h R u a
      (∀ i j, ‖(T-A₀) i j‖≤ε) →
      IsUnit T.det ∧ ‖T‖≤4 ∧ ‖T⁻¹‖≤2*K ∧
      ∀ i j, ‖T⁻¹ i j‖≤
        (1-((4*(2*K))^2)⁻¹)^((cyclicBlockDistance
          (ginibreRingAugmentedSite i) (ginibreRingAugmentedSite j)-1)/2)*(4*(2*K)^2) := by
  let K := max 1 ((2+(2/3)*δ⁻¹)^2*(δ⁻¹+9/2))
  let c := 3*(Fintype.card ((Fin k × Fin k) ⊕ (Fin k × Fin k)):ℝ)
  let ε := (2*K*(c+1))⁻¹
  have hK : 1≤K := le_max_left _ _
  have hK₀ : 0<K := zero_lt_one.trans_le hK
  have hc : 0≤c := by unfold c; positivity
  have hε : 0<ε := by unfold ε; positivity
  refine ⟨ε,K,hε,hK,?_⟩
  intro l a ha g h R u A₀ T hEntry
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  let site := @ginibreRingAugmentedSite l k
  let Site := Fin (l+1)
  let Internal := Fin k × Fin k
  let e : Site × (Internal ⊕ Internal) ≃ (Site × Internal) ⊕ (Site × Internal) :=
    Equiv.prodSumDistrib _ _ _
  have he (x : Site × (Internal ⊕ Internal)) : site (e x)=x.1 := by
    rcases x with ⟨i,j|j⟩ <;> rfl
  have hBand := ginibreBandedWithin_ringGaugedAugmented g h R u a
  have hFlatBand : ginibreBandedWithin (fun i j ↦ cyclicBlockDistance (site i) (site j)) 1 A₀ :=
    ginibreBandedWithin_ringGaugedAugmented _ _ _ _ _
  have hPt : ginibreBandedWithin (fun i j ↦ cyclicBlockDistance i.1 j.1) 1 ((T-A₀).submatrix e e) := by
    intro i j hij
    have hi : 1<cyclicBlockDistance (site (e i)) (site (e j)) := by simpa only [he] using hij
    change T (e i) (e j)-A₀ (e i) (e j)=0
    have hT : T (e i) (e j)=0 := hBand _ _ hi
    have h₀ : A₀ (e i) (e j)=0 := hFlatBand _ _ hi
    rw [hT,h₀,sub_zero]
  have hNorm : ‖T-A₀‖≤c*ε := by
    rw [← ginibreL2OperatorNorm_submatrix_equiv (T-A₀) e]
    simpa only [Nat.cast_one,show (2:ℝ)*1+1=3 by norm_num,c,Internal] using
      l2_norm_ginibrePeriodicBand_le _ hPt hε.le (fun i j ↦ hEntry (e i) (e j))
  have hPert : ‖T-A₀‖≤(2*K)⁻¹ := by
    refine hNorm.trans ?_
    unfold ε
    rw [mul_inv]
    calc
      _ = (2*K)⁻¹*(c*(c+1)⁻¹) := by ring
      _ ≤ (2*K)⁻¹*1 := by
        gcongr
        rw [← div_eq_mul_inv]
        exact (div_le_one (by positivity)).mpr (by linarith)
      _ = _ := mul_one _
  obtain ⟨hUnit,hA₀,hA₀Inv⟩ := isUnit_det_and_l2_norm_ginibreRingGaugedAugmentedFlat (l:=l) (k:=k) a hδ ha
  simpa only [show (3:ℝ)+1=4 by norm_num,Nat.reduceAdd] using
    isUnit_det_and_norm_entry_inv_ginibrePeriodicPerturbation site
      (show 0<(1:ℕ) by decide) A₀ T hUnit hBand (by norm_num : (1:ℝ)≤3) hK hA₀
      (hA₀Inv.trans (le_max_right _ _)) hPert

end NHBandPoisson
