module

public import NHBandPoisson.GinibreHaarOrbitalCornerLaw

/-! The measurable root chart orders the actual spectrum of the Haar principal corner almost surely. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {n : ℕ}
local notation "I" => Fin (n+1)
local notation "J" => Fin n ⊕ Fin 1
local notation "U" => ComplexUnitary J
local notation "V" => (Fin n → ℝ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

theorem measurableSet_ginibreOpenSimplex (n : ℕ) : MeasurableSet (ginibreOpenSimplex n) := by
  have h : ginibreOpenSimplex n = (⋂ i : Fin n, {p : Fin n → ℝ | 0 < p i}) ∩
      {p : Fin n → ℝ | ∑ i, p i < 1} := by
    ext p
    simp [ginibreOpenSimplex]
  rw [h]
  exact (MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const (measurable_pi_apply i)).inter
    (measurableSet_lt (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i) measurable_const)

theorem ae_ginibreOrbitalCornerWeightChart_mem :
    ∀ᵐ u ∂complexUnitaryHaar J, ginibreOrbitalCornerWeightChart u ∈ ginibreOpenSimplex n := by
  apply (ae_map_iff (μ:=complexUnitaryHaar J) (p:=fun p : V ↦ p ∈ ginibreOpenSimplex n)
    measurable_ginibreOrbitalCornerWeightChart.aemeasurable (measurableSet_ginibreOpenSimplex n)).mp
  rw [map_ginibreOrbitalCornerWeightChart]
  exact Measure.ae_smul_measure (ae_restrict_mem (measurableSet_ginibreOpenSimplex n)) (n.factorial : ℝ≥0∞)

theorem ginibreOrbitalCornerWeights_pos (u : U)
    (hu : ginibreOrbitalCornerWeightChart u ∈ ginibreOpenSimplex n) (i : I) :
    0 < ginibreOrbitalCornerWeights u i := by
  have h : (∀ j : Fin n, 0 < ginibreOrbitalCornerWeightChart u j) ∧
    (∑ j, ginibreOrbitalCornerWeightChart u j) < 1 := hu
  refine Fin.lastCases ?_ (fun j ↦ h.1 j) i
  have hSum := sum_ginibreOrbitalCornerWeights u
  rw [Fin.sum_univ_castSucc] at hSum
  change (∑ j, ginibreOrbitalCornerWeightChart u j)+ginibreOrbitalCornerWeights u (Fin.last n)=1 at hSum
  linarith [h.2]

theorem exists_ginibreUnitary_diagonalization_of_roots (A : M) (hA : A.IsHermitian)
    (b : V) (hB : Function.Injective b) (hRoots : ∀ i, A.charpoly.eval (b i:ℂ)=0) :
    ∃ q : ComplexUnitary (Fin n), A=q.val*Matrix.diagonal (fun i ↦ (b i:ℂ))*q.valᴴ := by
  classical
  have hMatch (i : Fin n) : ∃ j : Fin n, hA.eigenvalues j=b i := by
    have h := hRoots i
    rw [hA.charpoly_eq,Polynomial.eval_prod] at h
    simp only [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C] at h
    obtain ⟨j,_,hj⟩ := Finset.prod_eq_zero_iff.mp h
    exact ⟨j,(Complex.ofReal_injective (sub_eq_zero.mp hj)).symm⟩
  choose f hf using hMatch
  have hF : Function.Injective f := fun i j h ↦ hB ((hf i).symm.trans ((congrArg hA.eigenvalues h).trans (hf j)))
  let e := Equiv.ofBijective f hF.bijective_of_finite
  let q : ComplexUnitary (Fin n) :=
    ⟨hA.eigenvectorUnitary.val.submatrix (Equiv.refl _) e,
      Matrix.submatrix_equiv_mem_unitary.mpr hA.eigenvectorUnitary.property⟩
  have hVec (i : Fin n) : (fun r ↦ q.val r i) = ⇑(hA.eigenvectorBasis (e i)) := by
    funext r
    exact hA.eigenvectorUnitary_apply r (e i)
  have hMul : A*q.val=q.val*Matrix.diagonal (fun i ↦ (b i:ℂ)) := by
    ext r i
    rw [Matrix.mul_diagonal]
    change (A *ᵥ (fun j ↦ q.val j i)) r=q.val r i*(b i:ℂ)
    rw [hVec,hA.mulVec_eigenvectorBasis]
    have he : hA.eigenvalues (e i)=b i := hf i
    rw [he,← hVec]
    simp [Pi.smul_apply,Algebra.smul_def,mul_comm]
  refine ⟨q,?_⟩
  calc
    _ = A*(q.val*q.valᴴ) := by rw [complexUnitary_mul_conjTranspose,mul_one]
    _ = _ := by rw [← Matrix.mul_assoc,hMul]

theorem ginibreOrbitalCorner_diagonalization (a : I → ℝ) (ha : StrictMono a) (u : U)
    (hu : ginibreOrbitalCornerWeightChart u ∈ ginibreOpenSimplex n) :
    ∃ q : ComplexUnitary (Fin n),
      ginibreOrbitalCorner a u =
        q.val*Matrix.diagonal (fun i ↦ (ginibreInterlaceRoots a ha (ginibreOrbitalCornerWeightChart u) i:ℂ))*q.valᴴ := by
  classical
  let p := ginibreOrbitalCornerWeights u
  obtain ⟨b,hb,hPoly⟩ := exists_ginibreCornerRealPolynomial_roots a p ha
    (ginibreOrbitalCornerWeights_pos u hu) (sum_ginibreOrbitalCornerWeights u)
  have hChart : ginibreInterlaceChart a b = ginibreOrbitalCornerWeightChart u := by
    funext i
    change ginibreInterlaceWeight a b i.castSucc=p i.castSucc
    rw [ginibreInterlaceWeight_eq_of_factorization a p b ha.injective hPoly]
  rw [← hChart,ginibreInterlaceRoots_chart a ha hb]
  apply exists_ginibreUnitary_diagonalization_of_roots _ (isHermitian_ginibreOrbitalCorner a u) b
    (hb.strictMono ha.monotone).injective
  intro i
  rw [eval_ginibreOrbitalCorner_charpoly_ofReal]
  change (((ginibreCornerRealPolynomial a p).eval (b i):ℝ):ℂ)=0
  rw [hPoly,Polynomial.eval_prod]
  simp only [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _),Complex.ofReal_zero]

end NHBandPoisson
