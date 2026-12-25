module

public import NHBandPoisson.GinibreFrameCenteredRowShift

/-! Frozen closing weights yield the row-shift moment with an explicit
factor 1/L and with the centered weights E minus the identity. -/

@[expose] public noncomputable section

open MeasureTheory Matrix

namespace NHBandPoisson

variable {n k : ℕ}
local notation "I" => Fin (n+1)
local notation "D" => Fin k
local notation "R" => GinibreTangentShearComponent k
local notation "T" => RingIncrements (n+1)
local notation "M" => Matrix D D ℂ

theorem measurable_ginibreTangentConjugateShearRow_apply (i : I) (j : D) :
    Measurable (fun x : R → T ↦ ginibreTangentConjugateShearRow x i j) := by
  have hCoord (r : R) : Measurable (fun x : R → T ↦ (x r).val i) := by
    have h : Measurable (fun x : R → T ↦ (x r).val) :=
      measurable_subtype_coe.comp (measurable_pi_apply r)
    exact (measurable_pi_apply i).comp h
  let a (x : R → T) := (x (.inl j)).val i/Real.sqrt 2
  let b (x : R → T) := -(x (.inr j)).val i/Real.sqrt 2
  have ha : Measurable a := (hCoord (.inl j)).div_const _
  have hb : Measurable b := ((hCoord (.inr j)).neg).div_const _
  have he (x : R → T) : ginibreTangentConjugateShearRow x i j = (a x:ℂ)+(b x:ℂ)*Complex.I := by
    apply Complex.ext <;> simp [ginibreTangentConjugateShearRow,a,b,Complex.mul_re,Complex.mul_im]
  simp_rw [he]
  exact (Complex.measurable_ofReal.comp ha).add ((Complex.measurable_ofReal.comp hb).mul_const _)

set_option maxHeartbeats 2600000 in
theorem measurable_ginibreWeightedShear_sum (S : Finset I) (j : D) :
    Measurable (fun w : (I → M) × (R → T) ↦
      ∑ i ∈ S, (ginibreTangentConjugateShearRow w.2 i ᵥ* w.1 i) j) := by
  let A := (I → M) × (R → T)
  have hMat (i : I) : Measurable (fun w : A ↦ w.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have hE (i : I) (b : D) : Measurable (fun w : A ↦ w.1 i b j) := (hMat i).eval_matrix
  have hRow (i : I) (b : D) : Measurable (fun w : A ↦ ginibreTangentConjugateShearRow w.2 i b) :=
    (measurable_ginibreTangentConjugateShearRow_apply i b).comp measurable_snd
  apply Finset.measurable_fun_sum
  intro i _
  change Measurable (fun w : A ↦ ∑ b, ginibreTangentConjugateShearRow w.2 i b * w.1 i b j)
  exact Finset.measurable_fun_sum _ (fun b _ ↦ (hRow i b).mul (hE i b))

set_option maxHeartbeats 3500000 in
theorem exists_ginibreFrameFrozenRowShift_evenMoments
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k p : ℕ) :
    ∃ K > (0:ℝ), ∀ {q W : ℝ}, 0≤q → q≤1-δ → 0<W →
      ∀ (n : ℕ) (E : Fin (n+1) → Matrix (Fin k) (Fin k) ℂ), IsUnit (∑ i, E i).det →
      ∀ (j : Fin k) {A B : ℝ}, 0<A → 0<B →
        (∀ i a b, ‖(E i-1) a b‖≤A) → (∀ a b, ‖(ginibreFrameMeanWeight E)⁻¹ a b‖≤B) →
      let μ := Measure.pi (fun _ : GinibreTangentShearComponent k ↦
        (quadraticRingGaussianIncrementLaw q W n : Measure (RingIncrements (n+1))))
      let c (x : GinibreTangentShearComponent k → RingIncrements (n+1)) :=
        ginibreFrameRowMeanShift E (ginibreTangentConjugateShearRow x) j
      Integrable (fun x ↦ ‖c x‖^((p+1)*2)) μ ∧
        (∫ x, ‖c x‖^((p+1)*2) ∂μ) ≤ K*(A*B*Real.sqrt ((n+1:ℝ)/W)/(n+1))^((p+1)*2) := by
  obtain ⟨K,hK,hP⟩ := exists_ginibreWeightedShearPrefixEnvelope_evenMoments hδ hδ' k p
  let m := (p+1)*2
  refine ⟨1+K*(k:ℝ)^m,by positivity,?_⟩
  intro q W hq hq' hW n E hE j A B hA hB hΔ hInv μ c
  let Z := GinibreTangentShearComponent k → RingIncrements (n+1)
  let F (i : Fin (n+1)) := (E i-1)*(ginibreFrameMeanWeight E)⁻¹
  let L := (n+1:ℝ)
  let G := ginibreWeightedShearPrefixEnvelope F j
  have hKPos : 0<(k:ℝ) := Nat.cast_pos.mpr j.pos
  have hKAB : 0<(k:ℝ)*A*B := by positivity
  obtain ⟨hG,hBound⟩ := hP hq hq' hW n F j hKAB
    (fun i b ↦ norm_ginibreFrameCenteredRowWeight_le E hΔ hInv i b j)
  have he (x : Z) : ‖c x‖ = L⁻¹*‖∑ i, (ginibreTangentConjugateShearRow x i ᵥ* F i) j‖ :=
    norm_ginibreFrameRowMeanShift_apply_eq E _ hE (sum_ginibreTangentConjugateShearRow x) j
  have hN : Measurable (fun x : Z ↦ ‖c x‖) := by
    simp_rw [he]
    let u (x : Z) : (Fin (n+1) → Matrix (Fin k) (Fin k) ℂ) × Z := (F,x)
    have hu : Measurable u := measurable_const.prodMk measurable_id
    have hs := (measurable_ginibreWeightedShear_sum Finset.univ j).comp hu
    exact (continuous_norm.measurable.comp hs).const_mul _
  have hSlope : 0≤L⁻¹ := by unfold L; positivity
  have hPt (x : Z) : ‖c x‖^m≤(L⁻¹)^m*(G x)^m := by
    have hL : ‖c x‖≤L⁻¹*G x := by
      rw [he]
      exact mul_le_mul_of_nonneg_left (norm_ginibreWeightedShear_sum_le F j x) hSlope
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hL m
  have hGI := hG.const_mul ((L⁻¹)^m)
  have hI : Integrable (fun x ↦ ‖c x‖^m) μ := hGI.mono'
    (hN.pow_const m).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hPt x)
  refine ⟨hI,(integral_mono hI hGI hPt).trans ?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hBound (by positivity)).trans ?_
  have he' : (L⁻¹)^m*(K*((k:ℝ)*A*B*Real.sqrt ((n+1:ℝ)/W))^m) =
      K*(k:ℝ)^m*((A*B*Real.sqrt ((n+1:ℝ)/W))/L)^m := by
    simp only [div_eq_mul_inv,mul_pow]
    ring
  rw [he']
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)

end NHBandPoisson
