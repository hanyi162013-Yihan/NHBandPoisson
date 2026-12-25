module

public import NHBandPoisson.CrossoverSourcePositiveDefectReserve
public import NHBandPoisson.CrossoverPositiveDefectChart
public import NHBandPoisson.GinibreClosedFrameIncrementBounds
public import NHBandPoisson.GinibrePhysicalFrameVolterra

/-! The positive action bound applies to the actual closed physical
frame using exactly the regular coordinate chart and defect site cost. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator ComplexOrder

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "U[" k "," l "]" => (GinibreHermitianComponent k → RingIncrements (l+1))
local notation "X[" k "]" => HermitianMatrixCoordinates k
local notation "G" => frameMassGram
local notation "g" => frameMassIncrement

def crossoverSourcePositivePhysicalUnits {k l : ℕ} (u : U[k+1,l]) (i : Fin (l+1)) : M[k+1]ˣ :=
  ((Matrix.isUnit_iff_isUnit_det _).mpr (ginibreFramePhysicalPrefix_isUnit_det u i)).unit

theorem crossoverSourcePositivePhysicalUnits_val {k l : ℕ} (u : U[k+1,l]) (i : Fin (l+1)) :
    (crossoverSourcePositivePhysicalUnits u i:M[k+1]) = ginibreFramePhysicalPrefix u i :=
  IsUnit.unit_spec _

theorem crossoverSourcePositivePhysicalUnits_increment {k l : ℕ} (u : U[k+1,l]) (i : Fin (l+1)) :
    (g (finRotate (l+1)) (crossoverSourcePositivePhysicalUnits u) i : M[k+1]) =
      ginibreFrameTriangular (ginibreFrameClosedTangentField u i) := by
  simp only [frameMassIncrement,Units.val_mul,Matrix.coe_units_inv,crossoverSourcePositivePhysicalUnits_val]
  exact (ginibreFramePhysicalPrefix_relative_fields u i).2

theorem ginibreFrameCoordinateSize_le_two_sqrt_card_mul_norm {k : ℕ} (x : X[k+1]) :
    ginibreFrameCoordinateSize x ≤ 2*Real.sqrt (Fintype.card (GinibreHermitianComponent (k+1)):ℝ)*‖x‖ := by
  let d := (Fintype.card (GinibreHermitianComponent (k+1)):ℝ)
  have hd : 0≤d := Nat.cast_nonneg _
  apply (sq_le_sq₀ (ginibreFrameCoordinateSize_nonneg _) (by positivity)).mp
  rw [ginibreFrameCoordinateSize_sq,ginibreHermitianFrobeniusSq_eq_component]
  calc
    _ ≤ ∑ _ : GinibreHermitianComponent (k+1), (2*‖x‖)^2 := Finset.sum_le_sum fun i _ ↦ by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_ginibreHermitianTangentComponent_le_two_norm x i) 2
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_pow]
      change d*(2^2*‖x‖^2) = (2^2*(Real.sqrt d)^2)*‖x‖^2
      rw [Real.sq_sqrt hd]
      ring

theorem half_crossoverSourcePositiveDefectSiteCost_le_physicalLocalGap
    {k l : ℕ} (u : U[k+1,l]) (i : Fin (l+1)) :
    (crossoverPositiveDefectSiteCost (ginibreFrameClosedTangentField u i))/2 ≤
      crossoverSourcePositiveLocalGap (finRotate (l+1)) (crossoverSourcePositivePhysicalUnits u) i := by
  let e := finRotate (l+1)
  let H := crossoverSourcePositivePhysicalUnits u
  let A := G (g e H (e.symm i))⁻¹
  let B := G (g e H i)
  have hA : A.PosDef := frameMassGram_posDef _
  have hB : B.PosDef := frameMassGram_posDef _
  have hB' : B = crossoverFrameLeftGram (ginibreFrameClosedTangentField u i) := by
    unfold B frameMassGram crossoverFrameLeftGram
    rw [crossoverSourcePositivePhysicalUnits_increment u i]
  have hP := frameMassLocalJensenGap_lower_pairGaps A B hA hB
  change (frameMassPairJensenGap A+frameMassPairJensenGap B)/2 ≤
    crossoverSourcePositiveLocalGap e H i at hP
  have hN : 0 ≤ frameMassPairJensenGap A :=
    (mul_nonneg schurScalarCoercivityConstant_pos.le
      (Finset.sum_nonneg fun _ _ ↦ le_min (sq_nonneg _) (abs_nonneg _))).trans
        (frameMassPairJensenGap_lower A hA)
  unfold crossoverPositiveDefectSiteCost
  rw [← hB']
  exact (div_le_div_of_nonneg_right (le_add_of_nonneg_left hN) (by norm_num)).trans hP

set_option maxHeartbeats 15000000 in
theorem exists_crossoverSourcePositive_physical_defect_tapered_action_le
    (k : ℕ) {δ ε : ℝ} (hδ : 0<δ) (hε : 0<ε) :
    ∃ (ρ : ℝ) (m : ℕ) (θ b : ℝ), 0<ρ ∧ 0<m ∧ 0<θ ∧ 0<b ∧
      ∀ (l : ℕ) (u : U[k+1,l]) (a : ℂ) (C : M[k+1]), C.trace=0 →
      ∀ (q : ℝ), 0≤q → q≤1-δ → ‖a‖^2≤1-δ → ‖a‖≤1 → ‖(a • (1:M[k+1])+C).det‖^2=q^(k+1) →
      let e := finRotate (l+1)
      let H := crossoverSourcePositivePhysicalUnits u
      let f := ginibreFrameClosedTangentField u
      let D := Finset.univ.filter fun i ↦ ρ < ‖f i‖
      let w := crossoverSourcePositiveDefectTaper e D m
      let ψ := crossoverSourcePositiveScalarLocalAction e H (‖a‖^2)
      let J₀ := crossoverSourcePositiveLocalGap e H
      let v := crossoverSourcePositiveLocalVolume e H
      (∀ i ∉ D, ∀ p, |ginibreHermitianTangentComponent (f i) p| ≤ ε) ∧
      (∑ i, (if w i=1 then ψ i else (δ/4)*J₀ i))+θ*(∑ i, crossoverSourcePositiveSiteCost e H C i)+
        b*D.card-(12*(48*(k+1:ℝ))^2*8^4)*(∑ i ∈ Dᶜ, (ginibreFrameCoordinateSize (f i))^4)+
        (‖a‖^2-q)*(∑ i, w i*((k+1:ℝ)-v i)) ≤
        ∑ i, crossoverSourcePositiveLocalAction e H (a • (1:M[k+1])+C) q i := by
  let B := 2*Real.sqrt (Fintype.card (GinibreHermitianComponent (k+1)):ℝ)
  have hB : 0<B := by
    have h : 0 < Fintype.card (GinibreHermitianComponent (k+1)) := Fintype.card_pos_iff.mpr ⟨.inl 0⟩
    exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (by exact_mod_cast h))
  let ρ := min (ε/2) (1/(160*B))
  have hρ : 0<ρ := lt_min (half_pos hε) (by positivity)
  obtain ⟨b,hb,hDefect⟩ := exists_crossoverPositiveDefectSiteCost_gap k hρ
  obtain ⟨m,hm,θ,hθ,hReserve⟩ := exists_crossoverSourcePositive_defect_tapered_action_le (I := Fin (k+1))
    hδ (by norm_num : 0≤(1/20:ℝ)) (half_pos hb)
  refine ⟨ρ,m,θ,δ*(b/2)/8,hρ,hm,hθ,by positivity,?_⟩
  intro l u a C hC q hq hBulk hBulk' ha hDet e H f D w ψ J₀ v
  let r (i : Fin (l+1)) := if i∈D then 0 else 8*ginibreFrameCoordinateSize (f i)
  have hChart (i : Fin (l+1)) (hi : i ∉ D) : ‖f i‖≤ρ :=
    le_of_not_gt fun hh ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
  have hSize (i : Fin (l+1)) (hi : i ∉ D) : ginibreFrameCoordinateSize (f i) ≤ 1/160 := by
    have h := (ginibreFrameCoordinateSize_le_two_sqrt_card_mul_norm (f i)).trans
      (mul_le_mul_of_nonneg_left ((hChart i hi).trans (min_le_right _ _)) hB.le)
    refine h.trans_eq ?_
    change B*(1/(160*B))=1/160
    field_simp
  have hr (i : Fin (l+1)) : 0≤r i ∧ r i≤1/20 := by
    by_cases hi : i∈D
    · simp [r,hi]
    · have h := hSize i hi
      simp only [r,hi,ite_false]
      exact ⟨by positivity [ginibreFrameCoordinateSize_nonneg (f i)],by linarith only [h]⟩
  have hGood (i : Fin (l+1)) (hi : i ∉ D) : r i≤1/20 ∧ ‖(g e H i:M[k+1])-1‖≤r i ∧
      ‖((g e H i)⁻¹:M[k+1]ˣ).val-1‖≤r i := by
    have h := norm_ginibreFrameTriangular_and_inv_sub_one_le_size (f i) ((hSize i hi).trans (by norm_num))
    refine ⟨(hr i).2,?_,?_⟩
    · unfold r
      rw [ite_eq_right hi]
      change ‖(g (finRotate (l+1)) (crossoverSourcePositivePhysicalUnits u) i:M[k+1])-1‖≤_
      rw [crossoverSourcePositivePhysicalUnits_increment]
      exact h.1.trans (by linarith only [ginibreFrameCoordinateSize_nonneg (f i)])
    · unfold r
      rw [ite_eq_right hi,Matrix.coe_units_inv]
      change ‖(g (finRotate (l+1)) (crossoverSourcePositivePhysicalUnits u) i:M[k+1])⁻¹-1‖≤_
      rw [crossoverSourcePositivePhysicalUnits_increment]
      exact h.2
  have hBad (i : Fin (l+1)) (hi : i ∈ D) : b/2≤J₀ i :=
    (div_le_div_of_nonneg_right (hDefect (f i) (Finset.mem_filter.mp hi).2) (by norm_num)).trans
      (half_crossoverSourcePositiveDefectSiteCost_le_physicalLocalGap u i)
  refine ⟨?_,?_⟩
  · intro i hi p
    exact (abs_ginibreHermitianTangentComponent_le_two_norm _ _).trans
      (by linarith only [(hChart i hi).trans (min_le_left _ _)])
  have hh := hReserve e H a C hC q hq hBulk hBulk' ha (by simpa only [Fintype.card_fin] using hDet) D r hr hBad hGood
  have hQuartic : (∑ i, (r i)^4) = 8^4*(∑ i ∈ Dᶜ, (ginibreFrameCoordinateSize (f i))^4) := by
    rw [Finset.mul_sum,show Dᶜ = Finset.univ.filter (fun i ↦ i∉D) by ext i; simp,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    unfold r
    by_cases hi : i∈D <;> simp [hi,mul_pow]
  simpa only [hQuartic,Fintype.card_fin,Nat.cast_add,Nat.cast_one,mul_assoc] using hh

end NHBandPoisson
