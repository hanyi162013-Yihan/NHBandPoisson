module

public import NHBandPoisson.CrossoverConeWeylOrbitReconstruction

/-! The increasing logarithmic spectrum is continuous throughout the
positive cone, including at repeated eigenvalues. -/

public noncomputable section

open Filter Function Matrix Polynomial Set
open scoped ComplexOrder Matrix.Norms.Elementwise Topology

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "P[" k "]" => CrossoverPositiveCone k
local notation "V[" k "]" => Fin k → ℝ

private def positiveConeSpectrum {k : ℕ} (P : P[k]) : V[k] :=
  P.property.isHermitian.eigenvalues ∘ Tuple.sort P.property.isHermitian.eigenvalues

private theorem positiveConeSpectrum_pos {k : ℕ} (P : P[k]) (i : Fin k) :
    0 < positiveConeSpectrum P i := P.property.eigenvalues_pos _

private theorem positiveConeSpectrum_monotone {k : ℕ} (P : P[k]) :
    Monotone (positiveConeSpectrum P) := Tuple.monotone_sort _

private def realSpectrumDiagonal {k : ℕ} (x : V[k]) : M[k] :=
  Matrix.diagonal fun i ↦ (x i:ℂ)

private theorem charpoly_positiveConeSpectrum {k : ℕ} (P : P[k]) :
    (realSpectrumDiagonal (positiveConeSpectrum P)).charpoly = P.val.charpoly := by
  let hP := P.property.isHermitian
  let U := hP.eigenvectorUnitary
  let D := realSpectrumDiagonal hP.eigenvalues
  have h : P.val = (U.val*D)*U.valᴴ := hP.spectral_theorem
  rw [h,Matrix.charpoly_mul_comm,← Matrix.mul_assoc,← Matrix.star_eq_conjTranspose,
    Unitary.coe_star_mul_self,Matrix.one_mul]
  unfold D realSpectrumDiagonal positiveConeSpectrum
  rw [Matrix.charpoly_diagonal,Matrix.charpoly_diagonal]
  exact Equiv.prod_comp (Tuple.sort hP.eigenvalues) (fun i ↦ X-C (hP.eigenvalues i:ℂ))

private theorem sum_positiveConeSpectrum {k : ℕ} (P : P[k]) :
    ∑ i, positiveConeSpectrum P i = P.val.trace.re := by
  let hP := P.property.isHermitian
  let U := hP.eigenvectorUnitary
  let D := realSpectrumDiagonal hP.eigenvalues
  have h : P.val = (U.val*D)*U.valᴴ := hP.spectral_theorem
  rw [h,Matrix.trace_mul_comm,← Matrix.mul_assoc,← Matrix.star_eq_conjTranspose,
    Unitary.coe_star_mul_self,Matrix.one_mul]
  unfold D realSpectrumDiagonal
  rw [Matrix.trace_diagonal,Complex.re_sum]
  simp only [Complex.ofReal_re]
  exact Equiv.sum_comp (Tuple.sort hP.eigenvalues) hP.eigenvalues

private theorem realSpectrumDiagonal_roots {k : ℕ} (x : V[k]) :
    (realSpectrumDiagonal x).charpoly.roots = Finset.univ.val.map (fun i ↦ (x i:ℂ)) := by
  rw [realSpectrumDiagonal,Matrix.charpoly_diagonal,Polynomial.roots_prod]
  · simp
  · simp [Finset.prod_ne_zero_iff,Polynomial.X_sub_C_ne_zero]

private theorem realSpectrumDiagonal_charpoly_injOn {k : ℕ} :
    Set.InjOn (fun x : V[k] ↦ (realSpectrumDiagonal x).charpoly) {x | Monotone x} := by
  intro x hx y hy he
  have hm := congrArg Polynomial.roots he
  simp only [realSpectrumDiagonal_roots] at hm
  have hR := congrArg (Multiset.map Complex.re) hm
  simp only [Fin.univ_val_map,Multiset.map_coe,List.map_ofFn] at hR
  exact List.ofFn_injective
    (List.Perm.eq_of_sortedLE hx.sortedLE_ofFn hy.sortedLE_ofFn (Multiset.coe_eq_coe.mp hR))

private theorem continuous_positiveConeSpectrum (k : ℕ) :
    Continuous (positiveConeSpectrum : P[k] → V[k]) := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro P
  let tr (Q : P[k]) : ℝ := Q.val.trace.re
  let C := tr P + 1
  let K : Set V[k] := {x | ∀ i, x i ∈ Icc (0:ℝ) C} ∩ {x | Monotone x}
  have hTr : Continuous tr :=
    Complex.continuous_re.comp (continuous_subtype_val.matrix_trace)
  have hMono : IsClosed {x : V[k] | Monotone x} := by
    have h : {x : V[k] | Monotone x} = ⋂ (i : Fin k) (j : Fin k) (_ : i ≤ j), {x | x i ≤ x j} := by
      ext x
      simp [Monotone]
    rw [h]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_apply i) (continuous_apply j)
  have hK : IsCompact K := (isCompact_pi_infinite fun _ ↦ isCompact_Icc).inter_right hMono
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hB (Q : P[k]) (hQ : tr Q < C) : positiveConeSpectrum Q ∈ K := by
    refine ⟨fun i ↦ ⟨(positiveConeSpectrum_pos Q i).le,?_⟩,positiveConeSpectrum_monotone Q⟩
    apply le_trans (Finset.single_le_sum (fun j _ ↦ (positiveConeSpectrum_pos Q j).le)
      (Finset.mem_univ i))
    exact (sum_positiveConeSpectrum Q).trans_le hQ.le
  have hp : positiveConeSpectrum P ∈ K := hB P (by dsimp [C]; linarith)
  have hNear : ∀ᶠ Q in 𝓝 P, tr Q<C :=
    (isOpen_lt hTr continuous_const).mem_nhds (show tr P<C by dsimp [C]; linarith)
  have hQi : ∀ᶠ Q in 𝓝 P, positiveConeSpectrum Q ∈ K := hNear.mono fun Q hQ ↦ hB Q hQ
  let z (Q : P[k]) : K := if h : positiveConeSpectrum Q ∈ K then ⟨_,h⟩ else ⟨_,hp⟩
  have hzP : (z P).val = positiveConeSpectrum P := by simp [z,hp]
  have hz : (fun Q ↦ (z Q).val) =ᶠ[𝓝 P] positiveConeSpectrum := by
    filter_upwards [hQi] with Q hQ
    simp [z,hQ]
  let F (x : K) (m : ℕ) := (realSpectrumDiagonal x.val).charpoly.coeff m
  have hDiag : Continuous (realSpectrumDiagonal (k := k)) := by
    unfold realSpectrumDiagonal
    exact (continuous_pi fun i ↦ Complex.continuous_ofReal.comp (continuous_apply i)).matrix_diagonal
  have hF : Continuous F := continuous_pi fun m ↦
    ((continuous_charpoly_coeff m).comp hDiag).comp continuous_subtype_val
  have hInj : Injective F := by
    intro x y h
    apply Subtype.ext
    exact realSpectrumDiagonal_charpoly_injOn x.property.2 y.property.2
      (Polynomial.ext fun m ↦ congrFun h m)
  have hFe : (F ∘ z) =ᶠ[𝓝 P] fun Q ↦ fun m : ℕ ↦ Q.val.charpoly.coeff m := by
    filter_upwards [hz] with Q hQ
    funext m
    change (realSpectrumDiagonal (z Q).val).charpoly.coeff m = _
    rw [hQ,charpoly_positiveConeSpectrum]
  have hFP : F (z P) = fun m : ℕ ↦ P.val.charpoly.coeff m := by
    funext m
    change (realSpectrumDiagonal (z P).val).charpoly.coeff m = _
    rw [hzP,charpoly_positiveConeSpectrum]
  have hC : Tendsto (F ∘ z) (𝓝 P) (𝓝 (F (z P))) := by
    rw [hFP]
    exact (((continuous_pi fun m : ℕ ↦ continuous_charpoly_coeff (ι := Fin k) m).comp
      continuous_subtype_val).tendsto P).congr' hFe.symm
  have hZ := (hF.isClosedEmbedding hInj).isEmbedding.tendsto_nhds_iff.mpr hC
  exact (hzP ▸ (continuous_subtype_val.tendsto (z P)).comp hZ).congr' hz

private theorem crossoverConeSortedLogSpectrum_eq_log_spectrum {k : ℕ} (P : P[k]) :
    crossoverConeSortedLogSpectrum P.val = fun i ↦ Real.log (positiveConeSpectrum P i) := by
  let x := positiveConeSpectrum P
  have hList : (P.val.charpoly.roots.map (fun z ↦ Real.log z.re)).sort (· ≤ ·) =
      List.ofFn (fun i ↦ Real.log (x i)) := by
    rw [← charpoly_positiveConeSpectrum P,realSpectrumDiagonal_roots,Multiset.map_map]
    simp only [Function.comp_apply,Complex.ofReal_re,Fin.univ_val_map,Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp only [decide_eq_true_eq,← List.sortedLE_iff_pairwise]
    apply Monotone.sortedLE_ofFn
    intro i j hij
    exact Real.log_le_log (positiveConeSpectrum_pos P i) (positiveConeSpectrum_monotone P hij)
  ext i
  unfold crossoverConeSortedLogSpectrum
  rw [hList,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using i.isLt),List.getElem_ofFn]

theorem continuous_crossoverConeSortedLogSpectrum (k : ℕ) :
    Continuous (fun P : P[k] ↦ crossoverConeSortedLogSpectrum P.val) := by
  simp only [crossoverConeSortedLogSpectrum_eq_log_spectrum]
  apply continuous_pi
  intro i
  exact ((continuous_apply i).comp (continuous_positiveConeSpectrum k)).log
    (fun P ↦ (positiveConeSpectrum_pos P i).ne')

end NHBandPoisson
