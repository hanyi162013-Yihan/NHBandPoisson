module

public import NHBandPoisson.CrossoverCompactCubicPrefixTruncation
public import NHBandPoisson.GinibreCyclicAngularTail

/-! A short-window square-mean bound controls the lost part of the
full truncated cubic. The cyclic boundary of the shorter ring is
controlled by its one-site sixth moments. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal Matrix.Norms.Operator

namespace NHBandPoisson

set_option maxHeartbeats 15000000 in
theorem memLp_and_integral_sq_crossoverCompactCubicPrefix_error_le
    {L m k : ℕ} [NeZero L] [NeZero m]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : ℕ} (hm : m<L) (hN : 2*N≤m)
    (z : Fin L→Ω→Matrix (Fin k) (Fin k) ℂ) (hz : ∀ i,MemLp (z i) 6 μ)
    {v a r : ℝ} (hv : 0≤v) (hNorm : ∀ i,eLpNorm (z i) 6 μ≤ENNReal.ofReal v)
    (ha : |a|≤r) (hr : r<1) (D : ℝ) :
    let len := L-m+2*N
    let start : Fin L := ⟨m-N,by omega⟩
    let e := ginibreCyclicWindowIndex (show len≤L by omega) start
    let C (x : Ω) (i : Fin L) := ginibreCyclicAngularCubic a N (fun j ↦ z j x) i
    let P (x : Ω) (i : Fin m) := ginibreCyclicAngularCubic a N (fun j ↦ z (Fin.castLE hm.le j) x) i
    let A (x : Ω) := ∑ i∈Finset.univ.filter (fun i : Fin len ↦ N≤ i.val),C x (e i)
    let B := 192*(k:ℝ)*(v/(1-r))^3
    let T (x : Ω) := (∑ i,C x i)-(∑ i,P x i)
    MemLp A 2 μ → (∫ x,(A x)^2 ∂μ)≤D →
    MemLp T 2 μ ∧ (∫ x,(T x)^2 ∂μ)≤2*(D+((N:ℝ)*B)^2) := by
  intro len start e C P A B T hA hA₂
  let S : Finset (Fin m) := Finset.univ.filter (fun i ↦ i.val<N)
  let Z (x : Ω) := ∑ i∈S,P x i
  have hE : T=(fun x ↦ A x-Z x) := by
    funext x
    have h := sum_ginibreCyclicAngularCubic_sub_prefix_eq hm.le a N (fun j ↦ z j x)
    change T x=(∑ i∈Finset.univ.filter (fun i : Fin L ↦ ¬(N≤ i.val ∧ i.val<m)),C x i)-Z x at h
    rw [h,sum_crossoverCompactPrefixOmitted_eq_cyclicWindow hm hN (C x)]
  have hNM : N≤m := by omega
  have hCard : S.card=N := by
    let v : Fin N ↪ Fin m := ⟨Fin.castLE hNM,Fin.castLE_injective hNM⟩
    have he : (Finset.univ : Finset (Fin N)).map v=S := by
      ext i
      simp only [S,Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨j,rfl⟩
        exact j.isLt
      · intro hi
        exact ⟨⟨i.val,hi⟩,Fin.ext rfl⟩
    rw [← he,Finset.card_map,Finset.card_univ,Fintype.card_fin]
  have hZ : MemLp Z 2 μ ∧ eLpNorm Z 2 μ≤ENNReal.ofReal ((N:ℝ)*B) := by
    have h := eLpNorm_ginibreCyclicAngularCubic_finset_le
      (fun i : Fin m ↦ z (Fin.castLE hm.le i)) (fun _ ↦ hz _) hv
      (fun _ ↦ hNorm _) ha hr N S
    simpa only [hCard,Z,P,B] using h
  have hB : 0≤B := by unfold B; positivity
  have hZ₂ := (ginibreMemLp_two_and_integral_sq_le hZ.1.aestronglyMeasurable
    (mul_nonneg (Nat.cast_nonneg _) hB) hZ.2).2
  have hT : MemLp T 2 μ := hE ▸ hA.sub hZ.1
  have hIntT := (memLp_two_iff_integrable_sq hT.aestronglyMeasurable).mp hT
  have hIntA := (memLp_two_iff_integrable_sq hA.aestronglyMeasurable).mp hA
  have hIntZ := (memLp_two_iff_integrable_sq hZ.1.aestronglyMeasurable).mp hZ.1
  refine ⟨hT,?_⟩
  calc
    _ ≤ ∫ x,2*((A x)^2+(Z x)^2) ∂μ := by
      apply integral_mono hIntT ((hIntA.add hIntZ).const_mul 2)
      intro x
      rw [hE]
      exact (show (A x-Z x)^2≤2*((A x)^2+(Z x)^2) by nlinarith only [sq_nonneg (A x+Z x)])
    _ = 2*((∫ x,(A x)^2 ∂μ)+(∫ x,(Z x)^2 ∂μ)) := by
      rw [integral_const_mul,integral_add hIntA hIntZ]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hA₂ hZ₂) (by norm_num)

end NHBandPoisson
