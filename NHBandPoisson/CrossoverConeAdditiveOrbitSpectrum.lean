module

public import NHBandPoisson.CrossoverConeAdditiveOrbitalLaplace
public import NHBandPoisson.CrossoverConeWeylChamberKernel
public import NHBandPoisson.GinibreOrbitalCornerSpectrum
public import NHBandPoisson.GinibreTangentFrobeniusVolume

/-! The additive orbit in Frobenius coordinates retains its ordered
spectrum, and simple orbit directions form a dense family of Laplace tests. -/

public noncomputable section

open Filter Function Matrix MeasureTheory Set Unitary
open scoped InnerProductSpace Matrix.Norms.Elementwise Topology

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "U[" k "]" => ComplexUnitary (Fin k)
local notation "V[" k "]" => Fin k → ℝ
local notation "E[" k "]" => EuclideanSpace ℝ (GinibreHermitianComponent k)

attribute [local instance] complexLexOrder

theorem charpoly_ginibreHermitianOrbitalMatrix {k : ℕ} (x : V[k]) (u : U[k]) :
    (ginibreHermitianOrbitalMatrix x u).charpoly =
      (Matrix.diagonal (fun i ↦ (x i:ℂ))).charpoly := by
  unfold ginibreHermitianOrbitalMatrix
  rw [Unitary.conjStarAlgAut_apply]
  change (u.val*Matrix.diagonal (fun i ↦ (x i:ℂ))*u.valᴴ).charpoly = _
  rw [Matrix.charpoly_mul_comm,← Matrix.mul_assoc,complexUnitary_conjTranspose_mul,Matrix.one_mul]

def crossoverConeSortedAdditiveSpectrum {k : ℕ} (b : E[k]) : V[k] :=
  let B := hermitianMatrixOfCoordinates (ginibreHermitianTangentOfComponents b.ofLp)
  fun i ↦ (orderedEigenvalues B (Fin.cast (Fintype.card_fin k).symm i)).re

theorem measurable_crossoverConeSortedAdditiveSpectrum (k : ℕ) :
    Measurable (crossoverConeSortedAdditiveSpectrum (k := k)) := by
  let A (b : E[k]) := hermitianMatrixOfCoordinates (ginibreHermitianTangentOfComponents b.ofLp)
  have hA : Measurable A := (continuous_hermitianMatrixOfCoordinates k).measurable.comp
    (measurable_ginibreHermitianTangentOfComponents.comp
      (MeasurableEquiv.toLp 2 (GinibreHermitianComponent k → ℝ)).symm.measurable)
  apply Measurable.of_eval
  intro i
  exact Complex.continuous_re.measurable.comp
    ((measurable_orderedEigenvalues.eval (a := Fin.cast (Fintype.card_fin k).symm i)).comp hA)

set_option maxHeartbeats 1500000 in
theorem crossoverConeSortedAdditiveSpectrum_orbital {k : ℕ} (x : V[k]) (u : U[k]) :
    crossoverConeSortedAdditiveSpectrum (ginibreHermitianOrbitalReadout (x,u)) = x ∘ Tuple.sort x := by
  let y := x ∘ Tuple.sort x
  let A := ginibreHermitianOrbitalMatrix x u
  let D (z : V[k]) := Matrix.diagonal (fun i ↦ (z i:ℂ))
  have hA : hermitianMatrixOfCoordinates (ginibreHermitianTangentOfComponents
      (ginibreHermitianOrbitalReadout (x,u)).ofLp) = A :=
    ginibreHermitianMatrixOfComponents_readout (isHermitian_ginibreHermitianOrbitalMatrix _ _)
  have hD : A.charpoly = (D y).charpoly := by
    rw [charpoly_ginibreHermitianOrbitalMatrix,show Matrix.diagonal (fun i ↦ (x i:ℂ)) = D x from rfl]
    unfold D
    rw [Matrix.charpoly_diagonal,Matrix.charpoly_diagonal]
    exact (Equiv.prod_comp (Tuple.sort x) (fun i ↦ Polynomial.X-Polynomial.C (x i:ℂ))).symm
  have hRoot : rootList (D y) = List.ofFn (fun i ↦ (y i:ℂ)) := by
    unfold rootList D
    rw [Matrix.charpoly_diagonal,Polynomial.roots_prod]
    · simp only [Polynomial.roots_X_sub_C,Multiset.bind_singleton,Fin.univ_val_map,Multiset.coe_sort]
      apply List.mergeSort_of_pairwise
      simp only [decide_eq_true_eq,← List.sortedLE_iff_pairwise]
      apply Monotone.sortedLE_ofFn
      intro i j hij
      have h := Tuple.monotone_sort x hij
      change toLex ((y i:ℂ).re,(y i:ℂ).im) ≤ toLex ((y j:ℂ).re,(y j:ℂ).im)
      simp only [Complex.ofReal_re,Complex.ofReal_im,Prod.Lex.toLex_le_toLex]
      exact (lt_or_eq_of_le h).imp_right fun h₀ ↦ ⟨h₀,le_rfl⟩
    · simp [Finset.prod_ne_zero_iff,Polynomial.X_sub_C_ne_zero]
  ext i
  unfold crossoverConeSortedAdditiveSpectrum
  rw [hA,orderedEigenvalues_eq_of_charpoly_eq hD]
  unfold orderedEigenvalues
  simp [hRoot,y]

def crossoverConeSimpleOrbitalFrequencies (k : ℕ) : Set E[k] :=
  {b | ∃ x : V[k], ∃ u : U[k], Injective x ∧ b = ginibreHermitianOrbitalReadout (x,u)}

theorem smul_mem_crossoverConeSimpleOrbitalFrequencies {k : ℕ} {b : E[k]}
    (hb : b ∈ crossoverConeSimpleOrbitalFrequencies k) {t : ℝ} (ht : t≠0) :
    t • b ∈ crossoverConeSimpleOrbitalFrequencies k := by
  obtain ⟨x,u,hx,rfl⟩ := hb
  exact ⟨fun i ↦ t*x i,u,fun i j h ↦ hx (mul_left_cancel₀ ht h),
    (ginibreHermitianOrbitalReadout_smul t x u).symm⟩

theorem exists_strictMono_ginibreHermitianOrbitalReadout {k : ℕ} {b : E[k]}
    (hb : b ∈ crossoverConeSimpleOrbitalFrequencies k) :
    ∃ x : V[k], ∃ u : U[k], StrictMono x ∧ b = ginibreHermitianOrbitalReadout (x,u) := by
  obtain ⟨x,u,hx,rfl⟩ := hb
  let z := x ∘ Tuple.sort x
  let A := ginibreHermitianOrbitalMatrix x u
  have hz : StrictMono z := (Tuple.monotone_sort x).strictMono_of_injective (hx.comp (Tuple.sort x).injective)
  have hRoots (i : Fin k) : A.charpoly.eval (z i:ℂ) = 0 := by
    unfold A z
    rw [charpoly_ginibreHermitianOrbitalMatrix,Matrix.charpoly_diagonal,Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ (Tuple.sort x i)) ?_
    simp only [Function.comp_apply,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,sub_self]
  obtain ⟨v,hv⟩ := exists_ginibreUnitary_diagonalization_of_roots A
    (isHermitian_ginibreHermitianOrbitalMatrix x u) z hz.injective hRoots
  refine ⟨z,v,hz,?_⟩
  exact congrArg (fun Q : M[k] ↦ WithLp.toLp 2 (ginibreHermitianFrobeniusReadout Q)) hv

set_option maxHeartbeats 1700000 in
theorem dense_crossoverConeSimpleOrbitalFrequencies (k : ℕ) :
    Dense (crossoverConeSimpleOrbitalFrequencies k) := by
  intro b
  let B := hermitianMatrixOfCoordinates (ginibreHermitianTangentOfComponents b.ofLp)
  have hB : B.IsHermitian := isHermitian_hermitianMatrixOfCoordinates _
  let x := hB.eigenvalues
  let u := hB.eigenvectorUnitary
  have he : ginibreHermitianOrbitalReadout (x,u) = b := by
    unfold ginibreHermitianOrbitalReadout
    have h : ginibreHermitianOrbitalMatrix x u = B := hB.spectral_theorem.symm
    rw [h,show ginibreHermitianFrobeniusReadout B = b.ofLp from
      ginibreHermitianFrobeniusReadout_matrixOfComponents b.ofLp]
  let t (n : ℕ) : ℝ := 1/(n+1)
  let z (n : ℕ) (i : Fin k) := x i+t n*(i.val:ℝ)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hZ₀ (i : Fin k) : Tendsto (fun n ↦ z n i) atTop (𝓝 (x i)) := by
    simpa only [z,zero_mul,add_zero] using (ht.mul_const (i.val:ℝ)).const_add (x i)
  have hZ : Tendsto z atTop (𝓝 x) := tendsto_pi_nhds.mpr hZ₀
  have hInj : ∀ᶠ n in atTop, Injective (z n) := by
    refine (Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦
      show ∀ᶠ n in atTop, z n i = z n j → i=j from ?_).mono fun n h i j ↦ h i j
    by_cases h : x i=x j
    · refine Eventually.of_forall fun n hn ↦ ?_
      have ht₀ : t n ≠ 0 := by unfold t; positivity
      have hn' : t n*(i.val:ℝ)=t n*(j.val:ℝ) := by
        change x i+t n*(i.val:ℝ)=x j+t n*(j.val:ℝ) at hn
        rw [h] at hn
        linarith only [hn]
      exact Fin.ext (by exact_mod_cast mul_left_cancel₀ ht₀ hn')
    · have hO : IsOpen {p : ℝ × ℝ | p.1 ≠ p.2} :=
        (isClosed_eq continuous_fst continuous_snd).isOpen_compl
      have h' := ((hZ₀ i).prodMk_nhds (hZ₀ j)).eventually (hO.mem_nhds h)
      exact h'.mono fun _ hn heq ↦ (hn heq).elim
  have hT := ((continuous_ginibreHermitianOrbitalReadout (k := k)).tendsto (x,u)).comp
    (hZ.prodMk_nhds (tendsto_const_nhds (x := u)))
  rw [he] at hT
  exact mem_closure_of_tendsto hT (hInj.mono fun n hn ↦ ⟨z n,u,hn,rfl⟩)

end NHBandPoisson
