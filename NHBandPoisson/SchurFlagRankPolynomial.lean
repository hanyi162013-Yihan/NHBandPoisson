module

public import NHBandPoisson.SchurFlagSymmetricElimination
public import NHBandPoisson.PolynomialNull
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! A polynomial test for all selected minors of all ordered eigenspaces. -/

@[expose] public noncomputable section

open Matrix MvPolynomial MeasureTheory
open scoped Matrix BigOperators

namespace NHBandPoisson

variable {η B : Type*} [Fintype B] {n k : ℕ}

private theorem map_shifted_adjugate_apply {K L : Type*} [CommRing K] [CommRing L]
    (f : K →+* L) (A : Matrix (Fin n) (Fin n) K) (z : K) (i j : Fin n) :
    f ((z • 1 - A).adjugate i j) = (f z • 1 - A.map f).adjugate i j := by
  have he : (z • 1 - A).map f = f z • 1 - A.map f := by
    ext r s
    by_cases h : r = s <;> simp [Matrix.sub_apply,h]
  have hm := congrArg (fun M : Matrix (Fin n) (Fin n) L ↦ M i j)
    (RingHom.map_adjugate f (z • 1 - A))
  change f ((z • 1 - A).adjugate i j) = ((z • 1 - A).map f).adjugate i j at hm
  rwa [he] at hm

def schurFlagAdjugateMinor {K : Type*} [CommRing K] (A : Matrix (Fin n) (Fin n) K)
    (w : Fin n) (T : Fin k ↪ Fin n) (z : Fin k → K) : Matrix (Fin k) (Fin k) K :=
  .of fun i j ↦ (z j • 1 - A).adjugate (T i) w

theorem map_schurFlagAdjugateMinor {K L : Type*} [CommRing K] [CommRing L]
    (f : K →+* L) (A : Matrix (Fin n) (Fin n) K) (w : Fin n)
    (T : Fin k ↪ Fin n) (z : Fin k → K) :
    (schurFlagAdjugateMinor A w T z).map f = schurFlagAdjugateMinor (A.map f) w T (f ∘ z) := by
  ext i j
  exact map_shifted_adjugate_apply f A (z j) (T i) w

private def schurFlagRelabelEmbedding (τ : Equiv.Perm (Fin n)) :
    (Fin k ↪ Fin n) ≃ (Fin k ↪ Fin n) where
  toFun e := e.trans τ.toEmbedding
  invFun e := e.trans τ.symm.toEmbedding
  left_inv e := by ext j; simp
  right_inv e := by ext j; simp

def schurFlagRankSymmetricPolynomial
    (M : Matrix (Fin n) (Fin n) (SchurRankCoefficient η))
    (w : Fin n) (T : B → Fin k ↪ Fin n) :
    MvPolynomial (Fin n) (SchurRankCoefficient η) := by
  classical
  exact ∏ b : B, ∏ e : Fin k ↪ Fin n,
    (schurFlagAdjugateMinor (M.map MvPolynomial.C) w (T b) (fun j ↦ MvPolynomial.X (e j))).det

theorem schurFlagRankSymmetricPolynomial_isSymmetric
    (M : Matrix (Fin n) (Fin n) (SchurRankCoefficient η))
    (w : Fin n) (T : B → Fin k ↪ Fin n) :
    (schurFlagRankSymmetricPolynomial M w T).IsSymmetric := by
  classical
  intro τ
  unfold schurFlagRankSymmetricPolynomial
  simp only [map_prod]
  apply Finset.prod_congr rfl
  intro b _
  calc
    _ = ∏ e : Fin k ↪ Fin n,
        (schurFlagAdjugateMinor (M.map MvPolynomial.C) w (T b)
          (fun j ↦ MvPolynomial.X ((schurFlagRelabelEmbedding τ e) j))).det := by
      apply Finset.prod_congr rfl
      intro e _
      let f := (MvPolynomial.rename (R := SchurRankCoefficient η) τ).toRingHom
      change f (schurFlagAdjugateMinor (M.map MvPolynomial.C) w (T b)
        (fun j ↦ MvPolynomial.X (e j))).det = _
      rw [RingHom.map_det]
      change ((schurFlagAdjugateMinor (M.map MvPolynomial.C) w (T b)
        (fun j ↦ MvPolynomial.X (e j))).map f).det = _
      rw [map_schurFlagAdjugateMinor]
      have h : (M.map MvPolynomial.C).map f = M.map MvPolynomial.C := by
        apply Matrix.ext
        intro i j
        exact MvPolynomial.rename_C (⇑τ) (M i j)
      have hf : f ∘ (fun j : Fin k ↦ MvPolynomial.X (e j)) =
          fun j ↦ MvPolynomial.X ((schurFlagRelabelEmbedding τ e) j) := by
        funext j
        exact MvPolynomial.rename_X (⇑τ) (e j)
      rw [h,hf]
    _ = _ := (schurFlagRelabelEmbedding τ).prod_comp (fun e : Fin k ↪ Fin n ↦
      (schurFlagAdjugateMinor (M.map MvPolynomial.C) w (T b) (fun j ↦ MvPolynomial.X (e j))).det)

theorem eval₂_schurFlagRankSymmetricPolynomial
    (M : Matrix (Fin n) (Fin n) (SchurRankCoefficient η))
    (w : Fin n) (T : B → Fin k ↪ Fin n) (x : η → ℂ) (z : Fin n → ℂ) :
    (schurFlagRankSymmetricPolynomial M w T).eval₂ (MvPolynomial.eval x) z =
      ∏ b : B, ∏ e : Fin k ↪ Fin n,
        (schurFlagAdjugateMinor (M.map (MvPolynomial.eval x)) w (T b) (z ∘ e)).det := by
  classical
  let ev := MvPolynomial.eval₂Hom (MvPolynomial.eval x) z
  change ev (schurFlagRankSymmetricPolynomial M w T) = _
  simp only [schurFlagRankSymmetricPolynomial,map_prod]
  have he : (M.map MvPolynomial.C).map ev = M.map (MvPolynomial.eval x) := by
    apply Matrix.ext
    intro i j
    exact MvPolynomial.eval₂Hom_C (MvPolynomial.eval x) z (M i j)
  apply Finset.prod_congr rfl
  intro b _
  apply Finset.prod_congr rfl
  intro e _
  rw [RingHom.map_det]
  change ((schurFlagAdjugateMinor (M.map MvPolynomial.C) w (T b) (fun j ↦ MvPolynomial.X (e j))).map ev).det = _
  have hf : ev ∘ (fun j : Fin k ↦ MvPolynomial.X (e j)) = z ∘ e := by
    funext j
    exact MvPolynomial.eval₂Hom_X' (MvPolynomial.eval x) z (e j)
  rw [map_schurFlagAdjugateMinor,he,hf]

/-- A single witness where the flag minors are invertible certifies that
the offending locus has measure zero for independent continuous entries. -/
theorem ae_schurFlagAdjugateMinors_ne_zero [Fintype η]
    (M : Matrix (Fin n) (Fin n) (SchurRankCoefficient η))
    (w : Fin n) (T : B → Fin k ↪ Fin n) (μ : Measure ℂ) [SigmaFinite μ] [NullSingletonClass μ]
    (x₀ : η → ℂ) (z₀ : Fin n → ℂ)
    (hz₀ : Finset.univ.val.map z₀ = (M.map (MvPolynomial.eval x₀)).charpoly.roots)
    (hWitness : ∀ (b : B) (e : Fin k ↪ Fin n),
      (schurFlagAdjugateMinor (M.map (MvPolynomial.eval x₀)) w (T b) (z₀ ∘ e)).det ≠ 0) :
    ∀ᵐ x ∂Measure.pi (fun _ : η ↦ μ), ∀ z : Fin n → ℂ,
      Finset.univ.val.map z = (M.map (MvPolynomial.eval x)).charpoly.roots →
      ∀ (b : B) (e : Fin k ↪ Fin n),
        (schurFlagAdjugateMinor (M.map (MvPolynomial.eval x)) w (T b) (z ∘ e)).det ≠ 0 := by
  classical
  obtain ⟨P,hP⟩ := exists_schurRankEliminant M (schurFlagRankSymmetricPolynomial M w T)
    (schurFlagRankSymmetricPolynomial_isSymmetric M w T)
  have h0 : MvPolynomial.eval x₀ P ≠ 0 := by
    rw [hP x₀ z₀ hz₀,eval₂_schurFlagRankSymmetricPolynomial]
    exact Finset.prod_ne_zero_iff.mpr (fun b _ ↦ Finset.prod_ne_zero_iff.mpr (fun e _ ↦ hWitness b e))
  have hn : P ≠ 0 := fun hz ↦ h0 (by rw [hz,map_zero])
  filter_upwards [ae_eval_ne_zero_pi μ P hn] with x hx z hz b e
  rw [hP x z hz,eval₂_schurFlagRankSymmetricPolynomial] at hx
  exact Finset.prod_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp hx b (Finset.mem_univ _))
    e (Finset.mem_univ _)

end NHBandPoisson
