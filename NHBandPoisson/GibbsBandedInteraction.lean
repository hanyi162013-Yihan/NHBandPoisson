module

public import NHBandPoisson.GibbsWeightedInteraction
public import NHBandPoisson.BlockDecaySum
public import NHBandPoisson.SiteMinorDistanceBounds

/-! Exponentially decaying weights give a coordinate lower bound for
the positive parts of a banded Gibbs interaction. -/

@[expose] public section

open scoped Matrix

namespace NHBandPoisson

noncomputable def phaseDecayWeights {n : ℕ} (α : ℝ) (j i : Fin n) : ℝ :=
  Real.exp (-α*(openBlockDistance j i:ℝ))

theorem abs_phaseDecayWeights_sub_le {n : ℕ} {α : ℝ} (hα : 0≤α)
    (j i k : Fin n) {b : ℕ} (hDist : openBlockDistance i k≤b) :
    |phaseDecayWeights α j i-phaseDecayWeights α j k|≤
      (Real.exp (α*b)-1)*phaseDecayWeights α j k := by
  have h₁ : (openBlockDistance j i:ℝ)≤(openBlockDistance j k:ℝ)+(b:ℝ) := by
    exact_mod_cast (openBlockDistance_triangle j k i).trans
      (Nat.add_le_add_left (by rw [openBlockDistance_comm k i]; exact hDist) _)
  have h₂ : (openBlockDistance j k:ℝ)≤(openBlockDistance j i:ℝ)+(b:ℝ) := by
    exact_mod_cast (openBlockDistance_triangle j i k).trans (Nat.add_le_add_left hDist _)
  let u := phaseDecayWeights α j i
  let v := phaseDecayWeights α j k
  let p := Real.exp (α*b)
  have hUV : u≤p*v := by
    dsimp [u,p,v,phaseDecayWeights]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left h₂ hα])
  have hVU : v≤p*u := by
    dsimp [u,p,v,phaseDecayWeights]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left h₁ hα])
  have hp : 0≤p-1 := by
    dsimp [p]
    exact sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))
  change |u-v|≤(p-1)*v
  rcases le_total u v with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
    exact (show v-u≤(p-1)*u by linarith only [hVU]).trans (mul_le_mul_of_nonneg_left h hp)
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [hUV]

theorem sum_sq_phaseDecayWeights_le {n : ℕ} {α : ℝ} (hα : 0<α) (j : Fin n) :
    (∑ i, (phaseDecayWeights α j i)^2)≤2*(1+(2*α)⁻¹) := by
  have hEq (i : Fin n) :
      (phaseDecayWeights α j i)^2=Real.exp (-(2*α)*(openBlockDistance j i:ℝ)) := by
    unfold phaseDecayWeights
    rw [sq,← Real.exp_add]
    congr 1
    ring
  simp only [hEq]
  exact (sum_openBlockDecay_le j (show 0<2*α by positivity)).trans (min_le_right ..)

theorem sq_norm_le_weighted_phaseGibbsInteraction_pos {n b : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (g : Fin n → ℂ) (j : Fin n) {c M α ε : ℝ} (hc : 0≤c) (hα : 0≤α) (hε : 0≤ε)
    (hMargin : c≤2*(c-(Real.exp (α*b)-1)*M-ε*M))
    (hCoercive : ∀ x : Fin n → ℂ, c*(∑ i, ‖x i‖^2)≤phaseQuadraticEnergy A x)
    (hRow : ∀ i, (∑ k, ‖A i k‖)≤M) (hCol : ∀ k, (∑ i, ‖A i k‖)≤M)
    (hBand : ∀ i k, A i k≠0 → openBlockDistance i k≤b) :
    c*‖g j‖^2≤∑ i, (phaseDecayWeights α j i)^2*max (phaseGibbsInteraction A ε g i) 0 := by
  let w := phaseDecayWeights α j
  let S := ∑ i, (w i)^2*‖g i‖^2
  have hS₀ : 0≤S := Finset.sum_nonneg (fun i _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hS : ‖g j‖^2≤S := by
    have hj : w j=1 := by simp [w,phaseDecayWeights,openBlockDistance]
    simpa only [hj,one_pow,one_mul] using
      (Finset.single_le_sum (f := fun i ↦ (w i)^2*‖g i‖^2)
        (fun i _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ j))
  have hInter := weighted_phaseGibbsInteraction_lower A g w
    (fun i ↦ (Real.exp_pos _).le) (Real.one_le_exp_iff.mpr (by positivity) |> sub_nonneg.mpr)
    hε hCoercive hRow hCol (fun i k hk ↦ abs_phaseDecayWeights_sub_le hα j i k (hBand i k hk))
  calc
    _ ≤ c*S := mul_le_mul_of_nonneg_left hS hc
    _ ≤ 2*(c-(Real.exp (α*b)-1)*M-ε*M)*S := mul_le_mul_of_nonneg_right hMargin hS₀
    _ ≤ ∑ i, (w i)^2*phaseGibbsInteraction A ε g i := hInter
    _ ≤ _ := Finset.sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _))

end NHBandPoisson
