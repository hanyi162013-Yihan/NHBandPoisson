module

public import NHBandPoisson.GrowingDensityPinnedPrefactor

/-! Exponential control of the rescaled missing direction for the two
explicit table branches, and the resulting deterministic increment bound. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

theorem exists_growingDensityPinnedTable_branch_direction_tail {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ d : ℕ, ∃ c η W₀ : ℝ, 0 < c ∧ 0 < η ∧ 0 < W₀ ∧
      ∀ {n : ℕ} (r : Fin (n+1)), r.val+2*d+3 ≤ n →
      ∀ q ∈ Icc 0 (1-δ), ∀ W : ℕ, W₀ ≤ (W:ℝ) → (n:ℝ)*(2*Real.exp (-η*W)) ≤ c/6 →
      ∀ transverse : Bool, ∀ x : ℝ,
        let H (y : Fin n → ℝ) := Real.log (growingDensityPinnedBranchPrefactor W r transverse q y)
        let base := volume.withDensity (openPathGibbsWeight (fun _ ↦ q) W H)
        let t := growingDensityIncrementTilt r q
        let Z := growingDensityPinPartition base W t
        let a : ℕ := if transverse then 0 else 1
        let b : ℕ := if transverse then 1 else 0
        let p := growingDensityPinnedBetaWeight a (W-2+b) (fun u ↦ Z u/Z 0)
        ((∫ u in Ioo (0:ℝ) 1 ∩ {u | x < (W:ℝ)*u}, p u) / (∫ u in Ioo (0:ℝ) 1, p u)) ≤
          2*((a+1:ℕ):ℝ)*(a.factorial:ℝ)*(16/c)^(a+1)*Real.exp (-c*x/8) := by
  obtain ⟨d,c,η,W₁,hc,hη,hW₁,hTail⟩ := exists_growingDensityPin_branch_direction_tail hδ hδ'
    (show (0:ℝ) ≤ 20 by norm_num)
  let W₀ := max W₁ (12/δ)
  refine ⟨d,c,η,W₀,hc,hη,hW₁.trans_le (le_max_left _ _),?_⟩
  intro n r hr q hq W hW hSize transverse x H base t Z a b p
  have hWide : 12 ≤ δ*(W:ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hδ).mp ((le_max_right _ _).trans hW)
  have hTwo : 2 ≤ W := by
    have h := mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) W) hδ'
    exact_mod_cast (show (2:ℝ) ≤ W by linarith)
  have hH : Measurable H :=
    (continuous_log_growingDensityPinnedBranchPrefactor hTwo r transverse hq.1 hδ hq.2 hWide).measurable
  have hLip : ∀ i y a, H y-H (openPathCoordinateShift y i a) ≤ 20*|a| := by
    intro i y a
    exact log_growingDensityPinnedBranchPrefactor_coordinate_sub_le hTwo r transverse hq.1 hδ hq.2
      hWide y i a
  have hab : a+b=1 := by cases transverse <;> rfl
  exact hTail r hr q hq W ((le_max_left _ _).trans hW) hSize H hH hLip a b hab x

private theorem abs_bondResponse_sub_le_of_coefficient (q v : ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |bondResponse q a b-bondResponse v a b| ≤ 3*|q-v| := by
  let D := 1+a+b
  have hD : 1 ≤ D := by dsimp [D]; linarith
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  have haD : a ≤ D := by dsimp [D]; linarith
  have hExact : bondResponse q a b-bondResponse v a b = -(3*(q-v))*(a/D^2) := by
    unfold bondResponse
    change a/D*(1-3*q/D)-a/D*(1-3*v/D)=_
    field_simp [hD₀.ne']
    ring
  rw [hExact, abs_mul, abs_neg, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<3),
    abs_of_nonneg (div_nonneg ha (sq_nonneg D))]
  have hA : a/D^2 ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    have hD' := mul_le_mul_of_nonneg_left hD hD₀.le
    rw [mul_one, ← pow_two] at hD'
    exact haD.trans hD'
  exact mul_le_of_le_one_right (mul_nonneg (by norm_num) (abs_nonneg _)) hA

theorem growingDensityPin_abs_edgeScore_sub_le {n : ℕ} (r : Fin (n+1))
    {q u : ℝ} (hq : 0 ≤ q) (hu : 0 ≤ u) (y : Fin n → ℝ) (i : Fin n) :
    |openPathEdgeScore (fun _ ↦ q) y i-
       openPathEdgeScore (growingDensityPinEnergyCoefficient r q u) y i| ≤ 6*q*u := by
  let Q := growingDensityPinEnergyCoefficient r q u
  have hQ (j : Fin (n+1)) : |q-Q j| ≤ q*u := by
    unfold Q growingDensityPinEnergyCoefficient
    split
    · rw [show q-q*(1-u)=q*u by ring, abs_of_nonneg (mul_nonneg hq hu)]
    · rw [sub_self, abs_zero]
      exact mul_nonneg hq hu
  have hL : 0 ≤ openPathLeftNeighborRatio y i := by unfold openPathLeftNeighborRatio; split <;> positivity
  have hR : 0 ≤ openPathRightNeighborRatio y i := by unfold openPathRightNeighborRatio; split <;> positivity
  unfold openPathEdgeScore
  change |bondResponse q (Real.exp (y i)) (openPathLeftNeighborRatio y i)-
          bondResponse q (Real.exp (-y i)) (openPathRightNeighborRatio y i)-
        (bondResponse (Q i.castSucc) (Real.exp (y i)) (openPathLeftNeighborRatio y i)-
          bondResponse (Q i.succ) (Real.exp (-y i)) (openPathRightNeighborRatio y i))| ≤ _
  rw [sub_sub_sub_comm]
  have h₁ := (abs_bondResponse_sub_le_of_coefficient q (Q i.castSucc) (Real.exp_nonneg (y i)) hL).trans
    (mul_le_mul_of_nonneg_left (hQ i.castSucc) (by norm_num))
  have h₂ := (abs_bondResponse_sub_le_of_coefficient q (Q i.succ) (Real.exp_nonneg (-y i)) hR).trans
    (mul_le_mul_of_nonneg_left (hQ i.succ) (by norm_num))
  refine (abs_sub _ _).trans ((add_le_add h₁ h₂).trans ?_)
  linarith

theorem growingDensityPin_ordinary_increment_le {n : ℕ} (r : Fin (n+1))
    {q u δ g : ℝ} (hδ : 0 < δ) (hq : q ∈ Icc 0 (1-δ)) (hu : 0 ≤ u) (hg : 0 ≤ g)
    (hSmall : g+6*q*u ≤ 1/4) (y : Fin n → ℝ)
    (hScore : ∀ i, |openPathEdgeScore (growingDensityPinEnergyCoefficient r q u) y i| ≤ g) :
    ∀ i, |y i| ≤ max ((1000/δ)*(g+6*q*u))
      (Real.log 20*(14/(14+δ/1000))^pathBondDepth i) := by
  apply openPath_increment_le_of_scores (fun _ ↦ q) y hδ hq.1 hq.2 (fun _ ↦ hq.1)
    (fun _ ↦ hq.2.trans (by linarith)) (fun _ _ ↦ rfl)
    (add_nonneg hg (mul_nonneg (mul_nonneg (by norm_num) hq.1) hu)) hSmall
  intro i
  let a := openPathEdgeScore (fun _ ↦ q) y i
  let b := openPathEdgeScore (growingDensityPinEnergyCoefficient r q u) y i
  have h := abs_add_le (a-b) b
  rw [sub_add_cancel] at h
  have hDiff := growingDensityPin_abs_edgeScore_sub_le r hq.1 hu y i
  change |a-b| ≤ _ at hDiff
  have hb : |b| ≤ g := hScore i
  change |a| ≤ _
  linarith only [h, hDiff, hb]

end NHBandPoisson
