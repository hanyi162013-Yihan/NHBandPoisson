module

public import NHBandPoisson.GinibreHaarSimplexLaw
public import NHBandPoisson.GinibreOrbitalCornerRootMap
public import NHBandPoisson.GinibreOrbitalCornerSecular
public import Mathlib.Analysis.Matrix.Spectrum

/-! The corner weights under unitary Haar measure induce the interlacing density. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {n : ℕ}
local notation "I" => Fin (n+1)
local notation "J" => Fin n ⊕ Fin 1
local notation "U" => ComplexUnitary J
local notation "V" => (Fin n → ℝ)

def ginibreOrbitalCornerFull (a : I → ℝ) (u : U) : Matrix J J ℂ :=
  u.valᴴ*Matrix.diagonal (fun i : J ↦ (a (finSumFinEquiv i):ℂ))*u.val

def ginibreOrbitalCorner (a : I → ℝ) (u : U) : Matrix (Fin n) (Fin n) ℂ :=
  (ginibreOrbitalCornerFull a u).toBlocks₁₁

def ginibreOrbitalCornerWeights (u : U) : I → ℝ :=
  ginibreHaarColumnShares (Fin.last n) (ginibreUnitaryReindex finSumFinEquiv u)

def ginibreOrbitalCornerWeightChart (u : U) : V :=
  fun i ↦ ginibreOrbitalCornerWeights u i.castSucc

theorem ginibreOrbitalCornerWeights_apply (u : U) (i : I) :
    ginibreOrbitalCornerWeights u i=‖u.val (finSumFinEquiv.symm i) (.inr 0)‖^2 := by
  simp [ginibreOrbitalCornerWeights,ginibreHaarColumnShares,ginibreUnitaryReindex,Matrix.submatrix_apply]

theorem sum_ginibreOrbitalCornerWeights (u : U) :
    ∑ i, ginibreOrbitalCornerWeights u i=1 :=
  sum_ginibreHaarColumnShares _ _

theorem isHermitian_ginibreOrbitalCorner (a : I → ℝ) (u : U) :
    (ginibreOrbitalCorner a u).IsHermitian := by
  have hD : (Matrix.diagonal (fun i : J ↦ (a (finSumFinEquiv i):ℂ))).IsHermitian := by
    apply Matrix.isHermitian_diagonal_iff.mpr
    intro i
    simp [IsSelfAdjoint]
  exact (Matrix.isHermitian_conjTranspose_mul_mul u.val hD).submatrix Sum.inl

theorem eval_ginibreOrbitalCorner_charpoly_ofReal (a : I → ℝ) (u : U) (t : ℝ) :
    (ginibreOrbitalCorner a u).charpoly.eval (t:ℂ) =
      (((ginibreCornerRealPolynomial a (ginibreOrbitalCornerWeights u)).eval t:ℝ):ℂ) := by
  have hS : Matrix.scalar (Fin n) (t:ℂ)=(t:ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j
    by_cases hij : i=j <;> simp [Matrix.scalar,Matrix.smul_apply,hij]
  rw [Matrix.eval_charpoly,hS,ginibreOrbitalCorner,ginibreOrbitalCornerFull,
    det_ginibreOrbitalCorner_secular,ginibreCornerRealPolynomial_eval,Complex.ofReal_sum]
  apply Fintype.sum_equiv (finSumFinEquiv : J ≃ I)
  intro i
  rw [Complex.ofReal_mul,ginibreOrbitalCornerWeights_apply,Equiv.symm_apply_apply,Complex.ofReal_prod,Complex.ofReal_pow]
  congr 1
  apply Finset.prod_equiv (finSumFinEquiv : J ≃ I)
  · intro j
    simp
  · intro j _
    rw [Complex.ofReal_sub]

theorem measurable_ginibreOrbitalCornerWeightChart :
    Measurable (ginibreOrbitalCornerWeightChart (n:=n)) :=
  (measurable_pi_iff.mpr fun i : Fin n ↦ measurable_pi_apply i.castSucc).comp
    ((measurable_ginibreHaarColumnShares (Fin.last n)).comp
      (continuous_ginibreUnitaryReindex (finSumFinEquiv : J ≃ I)).measurable)

theorem map_ginibreOrbitalCornerWeightChart :
    (complexUnitaryHaar J).map ginibreOrbitalCornerWeightChart =
      (n.factorial : ℝ≥0∞) • (volume : Measure V).restrict (ginibreOpenSimplex n) := by
  let T (v : ComplexUnitary I) (i : Fin n) := ginibreHaarColumnShares (Fin.last n) v i.castSucc
  have hT : Measurable T := (measurable_pi_iff.mpr fun i : Fin n ↦ measurable_pi_apply i.castSucc).comp
    (measurable_ginibreHaarColumnShares (Fin.last n))
  let hE := measurePreserving_ginibreUnitaryReindex (finSumFinEquiv : J ≃ I)
  change (complexUnitaryHaar J).map (T ∘ ginibreUnitaryReindex finSumFinEquiv)=_
  rw [← Measure.map_map hT hE.measurable,hE.map_eq]
  exact map_ginibreHaarColumnShares_openSimplex (Fin.last n)

theorem lintegral_ginibreOrbitalCornerRoots (a : I → ℝ) (ha : StrictMono a) {F : V → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ u, F (ginibreInterlaceRoots a ha (ginibreOrbitalCornerWeightChart u)) ∂complexUnitaryHaar J) =
      (n.factorial:ℝ≥0∞) * ∫⁻ b in ginibreInterlaceDomain a,
        ENNReal.ofReal ((Matrix.vandermonde b).det/(Matrix.vandermonde a).det)*F b := by
  let G := F ∘ ginibreInterlaceRoots a ha
  have hG : Measurable G := hF.comp (measurable_ginibreInterlaceRoots a ha)
  change (∫⁻ u, G (ginibreOrbitalCornerWeightChart u) ∂complexUnitaryHaar J)=_
  rw [← lintegral_map hG measurable_ginibreOrbitalCornerWeightChart,
    map_ginibreOrbitalCornerWeightChart,lintegral_smul_measure,smul_eq_mul]
  rw [← lintegral_ginibreInterlaceRoots a ha F]
  rfl

end NHBandPoisson
