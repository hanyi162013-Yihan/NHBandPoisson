module

public import NHBandPoisson.RevisedCoreSigns

/-! A probability version of the finite sign argument. It only uses
the second and fourth moments, and only the input and output events
need to be measurable. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter

namespace NHBandPoisson

variable {J Ω E : Type*} [Fintype J] [DecidableEq J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [MeasurableSpace Ω]

theorem revisedCore_sign_tail_point (v : J → E) {t : ℝ} (ht : 0 < t)
    (h : t ≤ ∑ j, ‖v j‖^2) (F : (J → Bool) → ℝ)
    (hf : ∀ σ, 0 ≤ F σ) (hg : ∀ σ, t/2 ≤ ‖∑ j, revisedCoreSign σ j • v j‖^2 → F σ = 1) :
    (Fintype.card (J → Bool):ℝ) ≤ 12 * ∑ σ, F σ := by
  let N := (Fintype.card (J → Bool):ℝ)
  let T := ∑ j, ‖v j‖^2
  let X (σ : J → Bool) := ∑ j, revisedCoreSign σ j • v j
  have hp : 0 < T := ht.trans_le h
  obtain ⟨h₂,h₄⟩ := revisedCore_sign_moments v Finset.univ
  change (∑ σ, ‖X σ‖^2) = N*T at h₂
  change (∑ σ, ‖X σ‖^4) ≤ 3*N*T^2 at h₄
  have he (σ : J → Bool) :
      12*T*‖X σ‖^2 ≤ ‖X σ‖^4 + 36*T^2*F σ + 6*T^2 := by
    by_cases hs : t/2 ≤ ‖X σ‖^2
    · rw [hg σ hs]
      nlinarith [sq_nonneg (‖X σ‖^2-6*T)]
    · have hs' : ‖X σ‖^2 ≤ T/2 := (le_of_not_ge hs).trans (by gcongr)
      linarith [mul_le_mul_of_nonneg_left hs' hp.le,show 0 ≤ 36*T^2*F σ from
        mul_nonneg (by positivity) (hf σ),show 0 ≤ ‖X σ‖^4 by positivity]
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun σ _ ↦ he σ)
  rw [← Finset.mul_sum,h₂,Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 3*T^2)
  unfold N at *
  linarith

theorem revisedCore_sign_tail (μ : Measure Ω) [IsFiniteMeasure μ]
    (v : J → Ω → E) {t B : ℝ} (ht : 0 < t) (U : Set Ω) (D : (J → Bool) → Set Ω)
    (hu : MeasurableSet U) (hd : ∀ σ, MeasurableSet (D σ))
    (hin : ∀ x ∈ U, t ≤ ∑ j, ‖v j x‖^2)
    (hout : ∀ x σ, t/2 ≤ ‖∑ j, revisedCoreSign σ j • v j x‖^2 → x ∈ D σ)
    (hb : ∀ σ, μ.real (D σ) ≤ B) : μ.real U ≤ 12*B := by
  let N := (Fintype.card (J → Bool):ℝ)
  have hn : 0 < N := by unfold N; positivity
  have hi (σ) : Integrable ((D σ).indicator (1 : Ω → ℝ)) μ :=
    (integrable_const _).indicator (hd σ)
  have hp (x : Ω) : N * U.indicator (1 : Ω → ℝ) x ≤
      12 * ∑ σ, (D σ).indicator (1 : Ω → ℝ) x := by
    have hf (σ) : 0 ≤ (D σ).indicator (1 : Ω → ℝ) x :=
      indicator_nonneg (fun _ _ ↦ zero_le_one) _
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx,Pi.one_apply,mul_one]
      exact revisedCore_sign_tail_point (fun j ↦ v j x) ht (hin x hx) _ hf
        fun σ h ↦ indicator_of_mem (hout x σ h) _
    · rw [indicator_of_notMem hx,mul_zero]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun σ _ ↦ hf σ)
  have hh := integral_mono
    (((integrable_const _).indicator hu).const_mul N)
    ((integrable_finsetSum _ (fun σ _ ↦ hi σ)).const_mul 12) hp
  rw [integral_const_mul,integral_indicator_one hu,integral_const_mul,
    integral_finsetSum _ (fun σ _ ↦ hi σ)] at hh
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun σ _ ↦
    (integral_indicator_one (μ:=μ) (hd σ)).trans_le (hb σ))
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hsum
  exact le_of_mul_le_mul_left (hh.trans ((mul_le_mul_of_nonneg_left hsum (by norm_num)).trans_eq
    (mul_left_comm _ N B))) hn

end NHBandPoisson
