module

public import NHBandPoisson.CrossoverConeSimpleSpectrumBranch
public import NHBandPoisson.CrossoverConeSpectralEulerLimit
public import NHBandPoisson.GinibrePositiveFrameSmoothAction

/-! The lift of a smooth radial test to Cholesky increment
coordinates is smooth at a point with simple positive spectrum. -/

@[expose] public noncomputable section

open Filter Matrix
open scoped BigOperators ContDiff Matrix.Norms.Elementwise Topology

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent k
local notation "E[" k "]" => EuclideanSpace ℝ K[k]
local notation "V[" k "]" => Fin k → ℝ

private theorem contDiff_ginibreHermitianTangentOfComponents_local {k : ℕ} (n : ℕ∞ω) :
    ContDiff ℝ n (ginibreHermitianTangentOfComponents (k := k)) := by
  unfold ginibreHermitianTangentOfComponents
  apply ContDiff.prodMk
  · exact contDiff_pi.mpr fun i ↦ contDiff_apply ℝ (fun _ : K[k] ↦ ℝ) (.inl i)
  · apply contDiff_pi.mpr
    intro p
    let a (u : K[k] → ℝ) := u (.inr (.inl p)) / Real.sqrt 2
    let b (u : K[k] → ℝ) := u (.inr (.inr p)) / Real.sqrt 2
    have ha : ContDiff ℝ n a := (contDiff_apply ℝ (fun _ : K[k] ↦ ℝ) _).div_const _
    have hb : ContDiff ℝ n b := (contDiff_apply ℝ (fun _ : K[k] ↦ ℝ) _).div_const _
    have he : (fun u : K[k] → ℝ ↦ (⟨a u,b u⟩ : ℂ)) =
        (fun u ↦ (a u : ℂ) + Complex.I * (b u : ℂ)) := by
      funext u
      apply Complex.ext <;> simp
    change ContDiff ℝ n (fun u : K[k] → ℝ ↦ (⟨a u,b u⟩ : ℂ))
    rw [he]
    exact (Complex.ofRealCLM.contDiff.comp ha).add
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hb))

open scoped Matrix.Norms.L2Operator in
private theorem contDiff_crossoverCholeskyGaussianIncrement_entry {k : ℕ} (n : ℕ∞ω)
    (i j : Fin (k+1)) :
    ContDiff ℝ n (fun u : K[k+1] → ℝ ↦ crossoverCholeskyGaussianIncrement u i j) := by
  unfold crossoverCholeskyGaussianIncrement
  have h := (contDiff_ginibreFrameTriangular (k := k) n).comp
    (contDiff_ginibreHermitianTangentOfComponents_local n)
  exact contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_ginibreMatrix_entry h.contDiffAt i j

theorem contDiff_crossoverConeDiagonalIncrementGram {k : ℕ} (n : ℕ∞ω) (x : V[k+1]) :
    ContDiff ℝ n (crossoverConeDiagonalIncrementGram x) := by
  let D := Matrix.diagonal (fun i ↦ (Real.exp (x i / 2) : ℂ))
  let B (u : K[k+1] → ℝ) := D * crossoverCholeskyGaussianIncrement u
  have hB (i j : Fin (k+1)) : ContDiff ℝ n (fun u ↦ B u i j) := by
    simp only [B,D,Matrix.diagonal_mul]
    exact contDiff_const.mul (contDiff_crossoverCholeskyGaussianIncrement_entry n i j)
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  change ContDiff ℝ n (fun u ↦ (B u * (B u)ᴴ) i j)
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply]
  exact ContDiff.sum fun l _ ↦ (hB i l).mul
    (Complex.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp (hB j l))

theorem crossoverConeDiagonalIncrementGram_zero {k : ℕ} (x : V[k+1]) :
    crossoverConeDiagonalIncrementGram x 0 = Matrix.diagonal (fun i ↦ (Real.exp (x i) : ℂ)) := by
  have h0 : crossoverCholeskyGaussianIncrement (0 : K[k+1] → ℝ) = 1 := by
    unfold crossoverCholeskyGaussianIncrement
    have h : ginibreHermitianTangentOfComponents (0 : K[k+1] → ℝ) = 0 := by
      apply Prod.ext
      · rfl
      · funext p
        apply Complex.ext <;> simp [ginibreHermitianTangentOfComponents]
    rw [h,ginibreFrameTriangular_zero]
  unfold crossoverConeDiagonalIncrementGram
  simp only [h0,Matrix.mul_one,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal,Pi.star_apply]
  congr 1
  funext i
  rw [Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,← Real.exp_add,add_halves]

theorem contDiffAt_crossoverConeSpectralEulerTest {k : ℕ} {n : ℕ∞ω} (hn : n ≠ 0)
    (f : V[k+1] → ℝ) {x : V[k+1]} (hx : StrictMono x) (hf : ContDiffAt ℝ n f x) :
    ContDiffAt ℝ n (crossoverConeSpectralEulerTest f x) 0 := by
  let A (u : E[k+1]) := crossoverConeDiagonalIncrementGram x (WithLp.ofLp u)
  have hA : ContDiffAt ℝ n A 0 :=
    ((contDiff_crossoverConeDiagonalIncrementGram n x).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : K[k+1] ↦ ℝ)).toContinuousLinearMap.contDiff).contDiffAt
  have hHerm : ∀ᶠ u in 𝓝 (0 : E[k+1]), (A u).IsHermitian :=
    Filter.Eventually.of_forall fun u ↦ Matrix.isHermitian_mul_conjTranspose_self _
  have hA₀ : A 0 = Matrix.diagonal (fun i ↦ (Real.exp (x i) : ℂ)) :=
    crossoverConeDiagonalIncrementGram_zero x
  have hS := contDiffAt_crossoverConeSortedLogSpectrum_of_simple_diagonal hn hA hHerm
    (fun _ _ h ↦ Real.exp_lt_exp.mpr (hx h)) (fun _ ↦ Real.exp_pos _) hA₀
  have hs0 : crossoverConeSortedLogSpectrum (A 0) = x := by
    rw [hA₀,crossoverConeSortedLogSpectrum_diagonal hx]
  rw [← hs0] at hf
  exact hf.comp 0 hS

end NHBandPoisson
