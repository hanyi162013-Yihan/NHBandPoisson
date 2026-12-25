module

public import NHBandPoisson.CrossoverPhysicalActualTrace
public import NHBandPoisson.GinibreRingAugmentedRadialChart
public import NHBandPoisson.CrossoverResolventDifference

/-! Uniform radial, frame and angular smallness gives the flat inverse
replacement both in operator norm and in the row-sum norm. -/

@[expose] public noncomputable section

open Matrix Filter
open scoped Matrix.Norms.L2Operator Topology

namespace NHBandPoisson

variable {k : ℕ}
local notation "J[" l "]" => Fin (l+1)
local notation "M" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "U" => ComplexUnitary (Fin (k+1))
local notation "I[" l "]" => (J[l]×(Fin (k+1)×Fin (k+1)))

theorem l2_norm_crossoverPhysicalAugmented_sub_flat_le
    {l : ℕ} (g h R : J[l]→M) (y : J[l]→U) (a : ℂ) {ε : ℝ} (hε : 0≤ε) :
    let A := ginibreRingGaugedAugmentedFlat l (k+1) a
    let G := ginibreRingGaugedAugmented g h R y a
    (∀ i j,‖(G-A) i j‖≤ε) → ‖G-A‖≤6*((k+1:ℕ):ℝ)^2*ε := by
  intro A G hD
  let P := Fin (k+1)×Fin (k+1)
  let e : J[l]×(P⊕P)≃I[l]⊕I[l] := Equiv.prodSumDistrib _ _ _
  have he (i : J[l]×(P⊕P)) : ginibreRingAugmentedSite (e i)=i.1 := by
    rcases i with ⟨i,j|j⟩ <;> rfl
  have hg := ginibreBandedWithin_ringGaugedAugmented g h R y a
  have ha : ginibreBandedWithin (fun (i j : I[l]⊕I[l]) ↦
      cyclicBlockDistance (ginibreRingAugmentedSite i) (ginibreRingAugmentedSite j)) 1 A :=
    ginibreBandedWithin_ringGaugedAugmented _ _ _ _ _
  have hBand : ginibreBandedWithin (fun (i j : J[l]×(P⊕P)) ↦ cyclicBlockDistance i.1 j.1)
      1 ((G-A).submatrix e e) := by
    intro i j hij
    have hLag : 1<cyclicBlockDistance (ginibreRingAugmentedSite (e i)) (ginibreRingAugmentedSite (e j)) := by
      simpa only [he] using hij
    change G (e i) (e j)-A (e i) (e j)=0
    have hg₀ : G (e i) (e j)=0 := hg _ _ hLag
    rw [hg₀,ha _ _ hLag,sub_self]
  rw [← ginibreL2OperatorNorm_submatrix_equiv (G-A) e]
  have h := l2_norm_ginibrePeriodicBand_le _ hBand hε (fun i j ↦ hD (e i) (e j))
  refine h.trans_eq ?_
  simp only [P,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
  ring

set_option maxHeartbeats 3400000 in
theorem exists_crossoverPhysicalBase_vanishingEntryEnvelope
    (l : ℕ→ℕ) (a : ℕ→ℂ) (hL : ∀ n,3≤l n+1) (ha : ∀ n,‖a n‖≤1)
    (z : ℕ→Fin (k+1)→ℂ) (g h S : ∀ n,J[l n]→M) (y : ∀ n,J[l n]→U)
    (hClose : ∀ ε>0,∀ᶠ n in atTop,
      (∀ j,‖z n j‖≤1 ∧ ‖z n j-a n‖≤ε) ∧
      (∀ i,‖g n i-1‖≤ε ∧ ‖h n i-1‖≤ε ∧ ‖S n i-1‖≤ε) ∧
      (∀ i,‖((y n i)⁻¹*y n (finRotate (l n+1) i)).val-1‖≤ε)) :
    let R n (i : J[l n]) := S n i-ginibreRingRadialShift (z n) (y n) i
    let A n := ginibreRingGaugedAugmentedFlat (l n) (k+1) (a n)
    let G n := ginibreRingGaugedAugmented (g n) (h n) (R n) (y n) (a n)
    ∃ η : ℕ→ℝ,Tendsto η atTop (𝓝 0) ∧
      ∀ n,0≤η n ∧ ∀ i j,‖(G n-A n) i j‖≤η n := by
  intro R A G
  let η n := @norm _ Matrix.seminormedAddCommGroup.toNorm (G n-A n)
  have hη (n : ℕ) (i j : I[l n]⊕I[l n]) : ‖(G n-A n) i j‖≤η n :=
    Matrix.norm_entry_le_entrywise_sup_norm (G n-A n)
  have hη₀ (n : ℕ) : 0≤η n := (norm_nonneg _).trans (hη n (Sum.inl (0,0,0)) (Sum.inl (0,0,0)))
  refine ⟨η,?_,fun n ↦ ⟨hη₀ n,hη n⟩⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨b,hb,hA⟩ := exists_ginibreRingGaugedAugmented_entry_near (k+1) (by omega) (half_pos hε)
  obtain ⟨d,hd,hdb,hR⟩ := exists_ginibreRingRadial_normalForm_chart (k+1) (by omega) hb
  filter_upwards [hClose d hd] with n hn
  have hRad := hR (l n) (hL n) (a n) (ha n) (z n) (S n) (y n)
    hn.1 (fun i ↦ (hn.2.1 i).2.2) hn.2.2
  have hD := hA (l n) (a n) (ha n) (g n) (h n) (R n) (y n)
    (fun i ↦ (hn.2.1 i).1.trans hdb) (fun i ↦ (hn.2.1 i).2.1.trans hdb) hRad.2.1 hRad.2.2
  have hN : η n≤ε/2 := (Matrix.norm_le_iff (half_pos hε).le).mpr hD
  rw [dist_zero_right,Real.norm_of_nonneg (hη₀ n)]
  exact hN.trans_lt (half_lt_self hε)

theorem exists_crossoverPhysicalBase_inverse_freeze
    (l : ℕ→ℕ) (a : ℕ→ℂ) {δ : ℝ} (hδ : 0<δ) (ha : ∀ n,δ≤1-‖a n‖^2)
    (g h R : ∀ n,J[l n]→M) (y : ∀ n,J[l n]→U) (η : ℕ→ℝ)
    (hη : Tendsto η atTop (𝓝 0)) (hη₀ : ∀ᶠ n in atTop,0≤η n) :
    let A n := ginibreRingGaugedAugmentedFlat (l n) (k+1) (a n)
    let G n := ginibreRingGaugedAugmented (g n) (h n) (R n) (y n) (a n)
    (∀ᶠ n in atTop,∀ i j,‖(G n-A n) i j‖≤η n) →
    ∃ B>0, (∀ᶠ n in atTop,IsUnit (G n).det ∧ ‖(G n)⁻¹‖≤B) ∧
      Tendsto (fun n ↦ ‖(G n)⁻¹-(A n)⁻¹‖) atTop (𝓝 0) := by
  intro A G hEntry
  obtain ⟨ε,K,hε,hK,H⟩ := exists_ginibreRingGaugedAugmented_inverse_of_entry_near (k+1) (by omega) hδ
  have hG : ∀ᶠ n in atTop,IsUnit (G n).det ∧ ‖(G n)⁻¹‖≤2*K := by
    filter_upwards [hη.eventually_le_const hε,hEntry] with n hη hE
    have h := H (l n) (a n) (ha n) (g n) (h n) (R n) (y n) (fun i j ↦ (hE i j).trans hη)
    exact ⟨h.1,h.2.2.1⟩
  refine ⟨2*K,by positivity [zero_lt_one.trans_le hK],hG,?_⟩
  let B := (2+(2/3)*δ⁻¹)^2*(δ⁻¹+9/2)
  let C := 6*((k+1:ℕ):ℝ)^2
  have hB : 0≤B := by unfold B; positivity
  have hC : 0≤C := by unfold C; positivity
  have hA (n : ℕ) := isUnit_det_and_l2_norm_ginibreRingGaugedAugmentedFlat (l:=l n) (k:=k+1) (a n) hδ (ha n)
  have hPert : ∀ᶠ n in atTop,‖G n-A n‖≤C*η n := by
    filter_upwards [hη₀,hEntry] with n hη hE
    exact l2_norm_crossoverPhysicalAugmented_sub_flat_le (g n) (h n) (R n) (y n) (a n) hη hE
  have hLim : Tendsto (fun n ↦ (2*K*B*C)*η n) atTop (𝓝 0) :=
    by simpa only [mul_zero] using hη.const_mul (2*K*B*C)
  apply squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hLim
  filter_upwards [hG,hPert,hη₀] with n hg hp hη
  have h := norm_ginibreMatrix_inverse_sub_inverse_le (A n) (G n) (hA n).1 hg.1
  rw [norm_sub_rev (A n) (G n)] at h
  refine h.trans ?_
  have hInv : ‖(A n)⁻¹‖≤B := (hA n).2.2
  calc
    _ ≤ (2*K)*(C*η n)*B := by gcongr; exact hg.2
    _ = _ := by ring

end NHBandPoisson
