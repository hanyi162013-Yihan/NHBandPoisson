module

public import NHBandPoisson.RealPolynomialMomentDeterminant
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Group.Matrix

/-! Convergence of the scaled monomial moments determines the scaled
squared norm of the next orthogonal polynomial by a determinant ratio. -/

@[expose] public noncomputable section

open Filter Matrix Polynomial
open scoped Topology

namespace NHBandPoisson

private def scaledPolynomialMomentGram {ι : Type*} (j : ι → ℕ)
    (N : ℕ) (L : ℝ[X] →ₗ[ℝ] ℝ) : Matrix ι ι ℝ :=
  fun i k ↦ (N:ℝ)^(2*(j i+j k)+3)* L (X^(j i+j k))

private theorem determinant_scaledPolynomialMomentGram {ι : Type*} [Fintype ι] [DecidableEq ι]
    (j : ι → ℕ) (N : ℕ) (L : ℝ[X] →ₗ[ℝ] ℝ) :
    (scaledPolynomialMomentGram j N L).det =
      (∏ i, (N:ℝ)^(4*j i+3))*(realPolynomialMomentGram j L).det := by
  let A := realPolynomialMomentGram j L
  let s (i : ι) := (N:ℝ)^(2*j i+3)
  let t (i : ι) := (N:ℝ)^(2*j i)
  have h (i k : ι) : s i*t k = (N:ℝ)^(2*(j i+j k)+3) := by
    unfold s t
    rw [← pow_add]
    ring_nf
  have he : scaledPolynomialMomentGram j N L = Matrix.diagonal s*A*Matrix.diagonal t := by
    ext i k
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    change (N:ℝ)^(2*(j i+j k)+3)*L (X^(j i+j k)) = s i*L (X^(j i+j k))*t k
    rw [← h, mul_right_comm]
  rw [he,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_diagonal,mul_right_comm,
    ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [h]
  ring_nf

private theorem tendsto_determinant_scaledPolynomialMomentGram {ι : Type*} [Fintype ι] [DecidableEq ι]
    (j : ι → ℕ) (L : ℕ → ℝ[X] →ₗ[ℝ] ℝ) (A : ℝ[X] →ₗ[ℝ] ℝ)
    (h : ∀ k : ℕ, Tendsto (fun N : ℕ ↦ (N:ℝ)^(2*k+3)*L N (X^k)) atTop (𝓝 (A (X^k)))) :
    Tendsto (fun N ↦ (scaledPolynomialMomentGram j N (L N)).det) atTop
      (𝓝 (realPolynomialMomentGram j A).det) := by
  have hGram : Tendsto (fun N ↦ scaledPolynomialMomentGram j N (L N)) atTop
      (𝓝 (realPolynomialMomentGram j A)) := by
    exact tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun k ↦ h (j i+j k)
  have hC : Continuous (Matrix.det : Matrix ι ι ℝ → ℝ) := by
    change Continuous (fun M : Matrix ι ι ℝ ↦ M.det)
    simp only [Matrix.det_apply]
    fun_prop
  have hD : Tendsto (Matrix.det : Matrix ι ι ℝ → ℝ) (𝓝 (realPolynomialMomentGram j A))
      (𝓝 (realPolynomialMomentGram j A).det) := hC.continuousAt
  exact hD.comp hGram

set_option maxHeartbeats 3300000 in
theorem tendsto_scaled_orthogonalPolynomialSquareMoment
    (L : ℕ → ℝ[X] →ₗ[ℝ] ℝ) (A : ℝ[X] →ₗ[ℝ] ℝ)
    (hA : ∀ p : ℝ[X], p ≠ 0 → 0 < A (p*p))
    (h : ∀ k : ℕ, Tendsto (fun N : ℕ ↦ (N:ℝ)^(2*k+3)*L N (X^k)) atTop (𝓝 (A (X^k))))
    {d : ℕ} (hd : 0 < d) (p : ℕ → ℝ[X]) (hP : ∀ N, (p N).Monic)
    (hD : ∀ N, (p N).natDegree = d)
    (hOrth : ∀ N (q : ℝ[X]), q.degree < d → L N (p N*q) = 0) :
    let v := (realPolynomialMomentGram (leadingPolynomialMomentIndex d) A).det/
      (realPolynomialMomentGram (Fin.val : Fin d → ℕ) A).det
    0 < v ∧ Tendsto (fun N : ℕ ↦ (N:ℝ)^(4*d+3)*L N (p N*p N)) atTop (𝓝 v) := by
  obtain ⟨r,hr,hrd,hR⟩ := exists_monic_polynomial_orthogonal_to_lower_degrees A hA d
  let v := A (r*r)
  let j : Fin d → ℕ := Fin.val
  let k := leadingPolynomialMomentIndex d
  let A₀ := realPolynomialMomentGram j A
  let A₁ := realPolynomialMomentGram k A
  let B₀ (N : ℕ) := scaledPolynomialMomentGram j N (L N)
  let B₁ (N : ℕ) := scaledPolynomialMomentGram k N (L N)
  have h₀ : Tendsto (fun N ↦ (B₀ N).det) atTop (𝓝 A₀.det) :=
    tendsto_determinant_scaledPolynomialMomentGram j L A h
  have h₁ : Tendsto (fun N ↦ (B₁ N).det) atTop (𝓝 A₁.det) :=
    tendsto_determinant_scaledPolynomialMomentGram k L A h
  have hA₀ : A₀.det ≠ 0 := determinant_realPolynomialMomentGram_ne_zero A hA d
  have hA₁ : A₁.det = A₀.det*v :=
    determinant_momentGramWithLeadingTerm_eq_mul_square A hd hr hrd hR
  have hRatio := Tendsto.div h₁ h₀ hA₀
  have hv : 0 < A₁.det/A₀.det := by
    rw [hA₁,mul_div_cancel_left₀ _ hA₀]
    exact hA r hr.ne_zero
  exact ⟨hv,hRatio.congr' (by
      filter_upwards [h₀.eventually (isOpen_ne.mem_nhds hA₀)] with N hN
      have hDen : (B₀ N).det ≠ 0 := hN
      apply (div_eq_iff hDen).mpr
      change (scaledPolynomialMomentGram k N (L N)).det =
        (N:ℝ)^(4*d+3)*L N (p N*p N)*(scaledPolynomialMomentGram j N (L N)).det
      rw [determinant_scaledPolynomialMomentGram,determinant_scaledPolynomialMomentGram,
        determinant_momentGramWithLeadingTerm_eq_mul_square (L N) hd (hP N) (hD N) (hOrth N),
        Fintype.prod_sum_type,Fintype.prod_unique (fun a₂ : Unit ↦ (N:ℝ)^(4*k (.inr a₂)+3))]
      change (∏ i : Fin d, (N:ℝ)^(4*j i+3))*(N:ℝ)^(4*d+3)*
          ((realPolynomialMomentGram j (L N)).det*L N (p N*p N)) =
        (N:ℝ)^(4*d+3)*L N (p N*p N)*
          ((∏ i : Fin d, (N:ℝ)^(4*j i+3))*(realPolynomialMomentGram j (L N)).det)
      ring)⟩

end NHBandPoisson
