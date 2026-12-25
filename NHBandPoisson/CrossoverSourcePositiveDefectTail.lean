module

public import NHBandPoisson.CrossoverSourcePositiveDefectRelativeMass

/-! The collar sectors sum to a vanishing off-chart mass for the actual
translated positive likelihood at critical aspect ratios. -/

@[expose] public noncomputable section

open Matrix Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "U[" k "," n "]" => (GinibreHermitianComponent (k+1)→RingIncrements (n+1))
local notation "Y[" k "," n "]" => (Fin n→HermitianMatrixCoordinates (k+1))

theorem lintegral_crossoverSourcePositiveCollarUnion_le {k n : ℕ} (ρ : ℝ) (m : ℕ)
    (f : Y[k,n]→ℝ≥0∞) {s A : ℝ} (hs : 0≤s) (hA : 0≤A) (Z : ℝ≥0∞)
    (hSector : ∀ D : Finset (Fin (n+1)),
      (∫⁻ y, ({y : Y[k,n] | crossoverSourcePositiveDefectCollarSet ρ m y=D}).indicator f y)≤
        ENNReal.ofReal (A*s^D.card)*Z) :
    (∫⁻ y in {y : Y[k,n] | crossoverSourcePositiveDefectCollarSet ρ m y≠∅}, f y)≤
      ENNReal.ofReal (A*crossoverDefectSetSum (n+1) s)*Z := by
  let Γ := (Finset.univ : Finset (Fin (n+1))).powerset.erase ∅
  let S (D : Finset (Fin (n+1))) := {y : Y[k,n] | crossoverSourcePositiveDefectCollarSet ρ m y=D}
  have hm (D) : MeasurableSet (S D) := measurableSet_crossoverSourcePositiveDefectCollarSector ρ m D
  have hEq : {y : Y[k,n] | crossoverSourcePositiveDefectCollarSet ρ m y≠∅} = ⋃ D∈Γ,S D := by
    ext y
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Finset.mem_erase,Finset.mem_powerset,Finset.subset_univ,and_true,S,Γ]
    exact ⟨fun h ↦ ⟨_,h,rfl⟩,fun ⟨D,h,he⟩ ↦ he ▸ h⟩
  have hDis : Set.PairwiseDisjoint (↑Γ) S := by
    intro D _ E _ hDE
    exact Set.disjoint_left.mpr fun y hd he ↦ hDE (hd.symm.trans he)
  rw [hEq,lintegral_biUnion_finset hDis (fun D _ ↦ hm D)]
  calc
    _ ≤ ∑ D ∈ Γ, ENNReal.ofReal (A*s^D.card)*Z := Finset.sum_le_sum fun D _ ↦ by
      rw [← lintegral_indicator (hm D)]
      exact hSector D
    _ = _ := by
      rw [← Finset.sum_mul,← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mul_nonneg hA (pow_nonneg hs _)),← Finset.mul_sum]
      rfl

set_option maxHeartbeats 14500000 in
theorem tendsto_lintegral_crossoverSourcePositiveTranslatedLikelihood_offBox (k : ℕ)
    {δ H S η : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hH : 0<H) (hS : 0≤S) (hη : 0<η)
    (l W : ℕ→ℕ) (hL : Tendsto l atTop atTop) (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    (hRatio : ∀ᶠ n in atTop, (l n+1:ℝ)/(W n:ℝ)≤H)
    (a : ℕ→ℂ) (C : ℕ→M[k+1]) (B : ℕ→ℝ)
    (hTrace : ∀ᶠ n in atTop, (C n).trace=0)
    (hTri : ∀ᶠ n in atTop, (a n • (1:M[k+1])+C n).IsUpperTriangular)
    (hBulk : ∀ᶠ n in atTop, ‖a n‖^2≤1-δ)
    (hB : ∀ᶠ n in atTop, 0≤B n ∧ (∀ i, ‖C n i i‖≤B n) ∧ 16*(B n)^2≤δ/2 ∧
      (W n:ℝ)*(l n+1:ℝ)*(B n)^2≤S) :
    let q n := ‖a n‖^2
    Tendsto (fun n ↦ ∫⁻ u in (ginibreFrameClippingBox (k := k) (n := l n) η)ᶜ,
      ENNReal.ofReal (Real.exp (-(W n:ℝ)*ginibreFrameExactClosedRemainder (q n) u))*
        crossoverSourcePositiveTranslatedWeight (W n:ℝ) (a n) (C n) u
        ∂ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n)) atTop (𝓝 0) := by
  intro q
  obtain ⟨ρ,m,A,D,P,b,hρ,hm,hA,hD,hP,hb,hClip,hBound⟩ :=
    exists_crossoverSourcePositiveTranslatedHaar_relative_bounds k hδ hδ₁ hH hS hη
  let w (n : ℕ) := (W n:ℝ)
  let d := Fintype.card (GinibreHermitianComponent (k+1))
  let s n := P*Real.exp (-b*w n)
  let g n := A*w n^d*Real.exp (D*Real.sqrt (w n))*crossoverDefectSetSum (l n+1) (s n)
  have hLW : ∀ᶠ n in atTop, (((l n+1:ℕ):ℝ)) ≤ H*w n := by
    filter_upwards [hRatio,hWide.eventually_ge_atTop (1:ℝ)] with n hn hW
    simpa only [Nat.cast_add,Nat.cast_one] using (div_le_iff₀ (zero_lt_one.trans_le hW)).mp hn
  have hMajor := (tendsto_crossoverDefectSetSum_weighted w (fun n ↦ l n+1) hWide hH.le hD.le
    (zero_le_one.trans hP) hb hLW d 1).const_mul A
  have hg : Tendsto g atTop (𝓝 0) := by
    have hTop : Tendsto (fun n ↦ A*w n^d*Real.exp (D*Real.sqrt (w n))*
      crossoverDefectSetSum (l n+1) ((P*w n)*Real.exp (-b*w n))) atTop (𝓝 0) := by
      simpa only [pow_one,mul_zero,mul_assoc] using hMajor
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hTop ?_ ?_
    · exact Eventually.of_forall fun n ↦ mul_nonneg (by unfold w; positivity)
        (crossoverDefectSetSum_nonneg _ (by unfold s; positivity))
    · filter_upwards [hWide.eventually_ge_atTop 1] with n hn
      have hS' : s n ≤ (P*w n)*Real.exp (-b*w n) := by
        unfold s
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (zero_le_one.trans hP) hn) (Real.exp_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (by unfold w; positivity)
      unfold crossoverDefectSetSum
      exact Finset.sum_le_sum fun _ _ ↦ pow_le_pow_left₀ (by unfold s; positivity) hS' _
  have hg' : Tendsto (fun n ↦ ENNReal.ofReal (g n)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero,Function.comp_def] using
      (ENNReal.continuous_ofReal.continuousAt (x := 0)).tendsto.comp hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg'
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hWide.eventually hBound,hL.eventually_ge_atTop 2,hRatio,hWide.eventually_ge_atTop 1,
    hTrace,hTri,hBulk,hB] with n hWidth hN hR hW hTr hT hBq hb'
  have hWN : 0<W n := by exact_mod_cast (zero_lt_one.trans_le hW)
  let T := crossoverSourcePositiveHaarChart (k := k+1) (l := l n)
  let F := crossoverSourcePositiveTranslatedHaarWeight (l := l n) (W n) (a n) (C n)
  let S' := {y : Y[k,l n] | crossoverSourcePositiveDefectCollarSet ρ m y≠∅}
  let G := (ginibreFrameClippingBox (k := k) (n := l n) η)ᶜ
  let Z := ginibreFrameTangentFreePartition (k+1) (l n) (q n) (W n)
  let ν := ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n)
  let X (u : U[k,l n]) := ENNReal.ofReal (Real.exp (-(W n:ℝ)*ginibreFrameExactClosedRemainder (q n) u))*
    crossoverSourcePositiveTranslatedWeight (W n) (a n) (C n) u
  have hG : G⊆T ⁻¹' S' := fun u hu h ↦ hu (hClip (l n) u h)
  have hMS : MeasurableSet S' := (measurableSet_crossoverSourcePositiveDefectCollarSector ρ m ∅).compl
  have hTail : (∫⁻ y in S',F y) ≤ ENNReal.ofReal (g n)*Z := by
    have h := lintegral_crossoverSourcePositiveCollarUnion_le ρ m F (s := s n)
      (A := A*w n^d*Real.exp (D*Real.sqrt (w n))) (by unfold s; positivity) (by unfold w; positivity) Z
    have hR' : (((l n+1:ℕ):ℝ))/(W n:ℝ)≤H := by simpa only [Nat.cast_add,Nat.cast_one] using hR
    exact h (hWidth (l n) (by omega) hR' (a n) (C n) hTr hT hBq (B n) hb'.1 hb'.2.1 hb'.2.2.1 hb'.2.2.2)
  have hEq := lintegral_crossoverSourcePositiveTranslatedHaar_on_eq (W n) (a n) (C n) hδ hδ₁ hBq hWN hMS
  change (∫⁻ y in S',F y)=Z*(∫⁻ u in T ⁻¹' S',X u ∂ν) at hEq
  have hBnd : Z*(∫⁻ u in G,X u ∂ν) ≤ ENNReal.ofReal (g n)*Z :=
    (mul_le_mul' le_rfl (lintegral_mono_set hG)).trans (hEq.symm.le.trans hTail)
  obtain ⟨hZ₀,hZ₁,_⟩ := ginibreFrameTangentFreeDensity (k := k+1) (n := l n)
    (W := (W n:ℝ)) (sq_nonneg ‖a n‖) hδ hδ₁ hBq (by exact_mod_cast hWN)
  have h := mul_le_mul' (a := Z⁻¹) le_rfl hBnd
  rw [mul_comm (ENNReal.ofReal (g n)) Z,← mul_assoc,← mul_assoc,
    ENNReal.inv_mul_cancel hZ₀ hZ₁,one_mul,one_mul] at h
  exact h

end NHBandPoisson
