module

public import NHBandPoisson.CrossoverConeActualChamberDensity
public import NHBandPoisson.CrossoverConeHeatOrbitalLaw
public import NHBandPoisson.CrossoverConeWeylIdentityConfluence
public import NHBandPoisson.GinibreHaarSpectralPath
public import NHBandPoisson.GinibreOrbitalCornerSpectrum

/-! Invariance under unitary conjugation makes the chamber projection
determine the full positive cone law. -/

@[expose] public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Unitary
open scoped ENNReal ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "X[" k "]" => Fin k → ℝ
local notation "U[" k "]" => ComplexUnitary (Fin k)
local notation "Y[" k "]" => CrossoverWeylChamber k

private theorem crossoverConeSortedLogSpectrum_diagonal_of_monotone {k : ℕ} {x : X[k]}
    (hx : Monotone x) :
    crossoverConeSortedLogSpectrum (Matrix.diagonal (fun i ↦ (Real.exp (x i) : ℂ))) = x := by
  have hRoots : (Matrix.diagonal (fun i ↦ (Real.exp (x i) : ℂ))).charpoly.roots =
      Finset.univ.val.map (fun i : Fin k ↦ (Real.exp (x i) : ℂ)) := by
    rw [Matrix.charpoly_diagonal,Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff,Polynomial.X_sub_C_ne_zero]
  have hList : ((Matrix.diagonal (fun i ↦ (Real.exp (x i) : ℂ))).charpoly.roots.map
      (fun z ↦ Real.log z.re)).sort (· ≤ ·) = List.ofFn x := by
    rw [hRoots,Multiset.map_map]
    simp only [Function.comp_apply,Complex.ofReal_re,Real.log_exp,Fin.univ_val_map,Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp only [decide_eq_true_eq,← List.sortedLE_iff_pairwise]
    exact hx.sortedLE_ofFn
  ext i
  unfold crossoverConeSortedLogSpectrum
  rw [hList,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using i.isLt),List.getElem_ofFn]

set_option maxHeartbeats 1700000 in
theorem exists_crossoverConeOrbitalReadout_chamber {k : ℕ} (Q : M[k]) (hQ : Q.PosDef)
    (hSimple : StrictMono (crossoverConeSortedLogSpectrum Q)) :
    ∃ u : U[k], crossoverConeOrbitalReadout k ((crossoverConeChamberReadout k Q).val,u) = Q := by
  obtain ⟨u,x,hu⟩ := exists_ginibreHaarSpectralPath_one Q hQ
  let D := Matrix.diagonal (fun i ↦ (Real.exp (x i) : ℂ))
  have hQ₀ : crossoverConeOrbitalReadout k (x,u) = Q := by
    rw [← hu,ginibreHaarSpectralPath_eq_mul,crossoverConeOrbitalReadout,
      ginibreHermitianOrbitalMatrix,Unitary.conjStarAlgAut_apply,
      Matrix.star_eq_conjTranspose]
    simp only [one_mul,Complex.ofReal_exp]
  let σ := Tuple.sort x
  let z := x ∘ σ
  let b (i : Fin k) := Real.exp (z i)
  have hChar₀ : Q.charpoly = D.charpoly := by
    rw [← hQ₀,crossoverConeOrbitalReadout,ginibreHermitianOrbitalMatrix,Unitary.conjStarAlgAut_apply]
    change ((u.val*D)*u.valᴴ).charpoly = D.charpoly
    rw [Matrix.charpoly_mul_comm,← Matrix.mul_assoc,← Matrix.star_eq_conjTranspose,
      Unitary.coe_star_mul_self,Matrix.one_mul]
  have hChar : Q.charpoly = (Matrix.diagonal (fun i ↦ (b i : ℂ))).charpoly := by
    rw [hChar₀,Matrix.charpoly_diagonal,Matrix.charpoly_diagonal]
    exact (Equiv.prod_comp σ (fun i ↦ Polynomial.X - Polynomial.C (Real.exp (x i) : ℂ))).symm
  have hSpec : crossoverConeSortedLogSpectrum Q = z := by
    change (fun i ↦ ((Q.charpoly.roots.map (fun v ↦ Real.log v.re)).sort (· ≤ ·)).getD i.val 0) = z
    rw [hChar]
    exact crossoverConeSortedLogSpectrum_diagonal_of_monotone (Tuple.monotone_sort x)
  have hStrict : StrictMono z := hSpec ▸ hSimple
  have hRoots (i : Fin k) : Q.charpoly.eval (b i : ℂ) = 0 := by
    rw [hChar,Matrix.charpoly_diagonal,Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp
  obtain ⟨v,hv⟩ := exists_ginibreUnitary_diagonalization_of_roots Q hQ.isHermitian b
    (Real.exp_strictMono.comp hStrict).injective hRoots
  refine ⟨v,?_⟩
  rw [crossoverConeChamberReadout_val hSimple,hSpec]
  exact hv.symm

private theorem measurable_crossoverConeOrbitalReadout_fixed {k : ℕ} (x : X[k]) :
    Measurable (fun u : U[k] ↦ crossoverConeOrbitalReadout k (x,u)) := by
  have h : Continuous (fun u : U[k] ↦ (x,u)) := continuous_const.prodMk continuous_id
  exact ((continuous_crossoverConeOrbitalReadout k).comp h).measurable

theorem crossoverConeUnitary_congruence_orbitalReadout {k : ℕ}
    (x : X[k]) (u v : U[k]) :
    (u.val*crossoverConeOrbitalReadout k (x,v))*u.valᴴ = crossoverConeOrbitalReadout k (x,u*v) := by
  simp only [crossoverConeOrbitalReadout,ginibreHermitianOrbitalMatrix,Unitary.conjStarAlgAut_apply,
    Matrix.star_eq_conjTranspose]
  change (u.val*((v.val*_) * v.valᴴ))*u.valᴴ = ((u.val*v.val)*_) * (u.val*v.val)ᴴ
  simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]

set_option maxHeartbeats 2500000 in
theorem crossoverConeMeasure_eq_orbital_of_unitary_invariant {k : ℕ} (μ : Measure M[k])
    [IsProbabilityMeasure μ]
    (hSome : ∀ᵐ Q ∂μ, Q.PosDef ∧ StrictMono (crossoverConeSortedLogSpectrum Q))
    (hInv : ∀ u : U[k], μ.map (fun Q ↦ (u.val*Q)*u.valᴴ) = μ) :
    μ = ((μ.map (crossoverConeChamberReadout k)).prod (complexUnitaryHaar (Fin k))).map
      (fun p : Y[k] × U[k] ↦ crossoverConeOrbitalReadout k (p.1.val,p.2)) := by
  let A := crossoverConeChamberReadout k
  let m := complexUnitaryHaar (Fin k)
  let F (p : U[k] × M[k]) := (p.1.val*p.2)*p.1.valᴴ
  let O (p : Y[k] × U[k]) := crossoverConeOrbitalReadout k (p.1.val,p.2)
  have hF : Measurable F := by
    have hU : Continuous (fun p : U[k] × M[k] ↦ p.1.val) := continuous_subtype_val.comp continuous_fst
    exact ((hU.matrix_mul continuous_snd).matrix_mul hU.matrix_conjTranspose).measurable
  have hO : Measurable O :=
    (continuous_crossoverConeOrbitalReadout k).measurable.comp
      ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
  apply Measure.ext_of_lintegral
  intro f hf
  have hF' : Measurable (fun p : U[k] × M[k] ↦ f (F p)) := hf.comp hF
  have hO' : Measurable (fun p : Y[k] × U[k] ↦ f (O p)) := hf.comp hO
  have hOuter : Measurable (fun y : Y[k] ↦ ∫⁻ u, f (O (y,u)) ∂m) :=
    hO'.lintegral_prod_right
  have hInner (u : U[k]) : (∫⁻ Q, f (F (u,Q)) ∂μ) = ∫⁻ Q, f Q ∂μ := by
    have hC : Measurable (fun Q : M[k] ↦ (u.val*Q)*u.valᴴ) :=
      ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable
    change (∫⁻ Q, f ((u.val*Q)*u.valᴴ) ∂μ) = _
    rw [← lintegral_map hf hC,hInv u]
  have hOrbit : ∀ᵐ Q ∂μ, (∫⁻ u, f (F (u,Q)) ∂m) = ∫⁻ u, f (O (A Q,u)) ∂m := by
    filter_upwards [hSome] with Q hQ
    obtain ⟨v,hv⟩ := exists_crossoverConeOrbitalReadout_chamber Q hQ.1 hQ.2
    have hMove (u : U[k]) : f (F (u,Q)) = f (O (A Q,u*v)) := by
      change f ((u.val*Q)*u.valᴴ) = f (crossoverConeOrbitalReadout k ((A Q).val,u*v))
      apply congrArg f
      calc
        _ = (u.val*crossoverConeOrbitalReadout k ((A Q).val,v))*u.valᴴ := by rw [hv]
        _ = _ := crossoverConeUnitary_congruence_orbitalReadout _ _ _
    simp_rw [hMove]
    exact (measurePreserving_mul_right m v).lintegral_comp
      (hf.comp (measurable_crossoverConeOrbitalReadout_fixed (A Q).val))
  calc
    _ = ∫⁻ p, f (F p) ∂m.prod μ := by
      rw [lintegral_prod _ hF'.aemeasurable]
      simp_rw [hInner,lintegral_const,measure_univ,mul_one]
    _ = ∫⁻ Q, (∫⁻ u, f (O (A Q,u)) ∂m) ∂μ := by
      rw [lintegral_prod_symm _ hF'.aemeasurable]
      exact lintegral_congr_ae hOrbit
    _ = _ := by
      rw [lintegral_map hf hO,lintegral_prod _ hO'.aemeasurable,
        lintegral_map hOuter (measurable_crossoverConeChamberReadout k)]

end NHBandPoisson
