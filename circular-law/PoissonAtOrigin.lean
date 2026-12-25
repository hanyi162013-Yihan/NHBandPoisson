module

public import PoissonWithCircularLower
public import NHBandPoisson.PoissonExplicitOriginScale

/-! The explicit unfolding stated after Theorem 1.4, including arbitrary
center sequences approaching the origin on the required scale. -/

@[expose] public section

open Filter
open scoped Topology

namespace NHBandPoisson

theorem theorem1_4_explicitOriginScale
    (W L : ℕ → ℕ) (z : ℕ → ℂ) (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hWide : Tendsto W atTop atTop) (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hBandwidth : Tendsto (fun n ↦ (W n:ℝ)*Real.log ((W n*L n:ℕ):ℝ)^(3/2:ℝ)/
      Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0))
    (hCenter : Tendsto (fun n ↦ ‖z n‖*(W n:ℝ)*Real.sqrt (Real.log (2*(W n:ℝ)))) atTop (𝓝 0)) :
    Tendsto (fun n ↦ scaledBandSpectralPointProcessLaw (matrixLaw (W n) (L n))
      (Real.sqrt (((W n*L n:ℕ):ℝ)/Real.pi)) (z n)) atTop (𝓝 unitPlanarPoissonLaw) := by
  let δ : ℝ := 1/2
  have hδ : 0<δ := by norm_num [δ]
  have hδ' : δ<1 := by norm_num [δ]
  have h₀ : (0:ℂ)∈bulk δ := by change ‖(0:ℂ)‖^2≤1-δ; norm_num [δ]
  let b := Real.sqrt (Real.log 2)
  have hb : 0<b := Real.sqrt_pos.mpr (Real.log_pos (by norm_num))
  have hBulk : ∀ᶠ n in atTop,z n∈bulk δ := by
    filter_upwards [(tendsto_order.mp hCenter).2 (b/2) (by positivity)] with n hn
    have hw : (1:ℝ)≤W n := by exact_mod_cast hW n
    have hB : b≤Real.sqrt (Real.log (2*(W n:ℝ))) :=
      Real.sqrt_le_sqrt (Real.log_le_log (by norm_num) (by linarith))
    have hs : ‖z n‖*b≤‖z n‖*(W n:ℝ)*Real.sqrt (Real.log (2*(W n:ℝ))) :=
      (mul_le_mul_of_nonneg_left hB (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (norm_nonneg _) hw) (Real.sqrt_nonneg _))
    have hZ : ‖z n‖<1/2 := by
      by_contra! h
      have hh := mul_le_mul_of_nonneg_right h hb.le
      linarith only [hh,hs,hn]
    change ‖z n‖^2≤1-δ
    unfold δ
    nlinarith only [hZ,norm_nonneg (z n),sq_le_sq₀ (norm_nonneg (z n)) (by norm_num : (0:ℝ)≤1/2) |>.mpr hZ.le]
  classical
  let ζ (n : ℕ) : ℂ := if z n∈bulk δ then z n else 0
  have hζ (n : ℕ) : ζ n∈bulk δ := by by_cases h : z n∈bulk δ <;> simp [ζ,h,h₀]
  have hEq : z =ᶠ[atTop] ζ := hBulk.mono fun n hn ↦ by simp [ζ,hn]
  have hCenterζ := hCenter.congr' (hEq.mono fun n hn ↦ by
    change ‖z n‖*(W n:ℝ)*Real.sqrt (Real.log (2*(W n:ℝ)))=
      ‖ζ n‖*(W n:ℝ)*Real.sqrt (Real.log (2*(W n:ℝ)))
    rw [hn])
  refine (poisson_explicitOriginScale_pointProcess_of_bulkLower hδ hδ'
    (exists_bulkMeanDensityLimit_lower hδ hδ') W L ζ hW hL hζ hWide hN hBandwidth hCenterζ).congr' ?_
  exact hEq.mono fun n hn ↦ by
    let s := Real.sqrt (((W n*L n:ℕ):ℝ)/Real.pi)
    change scaledBandSpectralPointProcessLaw (matrixLaw (W n) (L n)) s (ζ n)=
      scaledBandSpectralPointProcessLaw (matrixLaw (W n) (L n)) s (z n)
    rw [hn]

end NHBandPoisson
