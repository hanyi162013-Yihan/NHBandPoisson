module

public import NHBandPoisson.CrossoverConeSortedSpectrumGenerator
public import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! The implicit function theorem gives smooth eigenvalue branches at
a diagonal point with simple positive spectrum. -/

@[expose] public noncomputable section

open Filter Function Matrix Polynomial
open scoped BigOperators ContDiff Matrix.Norms.Elementwise Topology

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

private def coneCharacteristicRealPart {k : ℕ} (A : M[k]) (s : ℝ) : ℝ :=
  (A.charpoly.eval (s : ℂ)).re

private theorem contDiffAt_coneCharacteristicRealPart {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : ℕ} {A : E → M[k]} {u : E} {s : ℝ} {n : ℕ∞ω}
    (hA : ContDiffAt ℝ n A u) :
    ContDiffAt ℝ n (fun p : E × ℝ ↦ coneCharacteristicRealPart (A p.1) p.2) (u,s) := by
  let B (p : E × ℝ) := Matrix.scalar (Fin k) (p.2 : ℂ) - A p.1
  have hEntry (i j : Fin k) : ContDiffAt ℝ n (fun p ↦ B p i j) (u,s) := by
    have hAij : ContDiffAt ℝ n (fun p : E × ℝ ↦ A p.1 i j) (u,s) :=
      (contDiffAt_pi.mp (contDiffAt_pi.mp hA i) j).comp (u,s) contDiffAt_fst
    refine ContDiffAt.sub ?_ hAij
    by_cases h : i = j
    · subst j
      simp only [Matrix.scalar_apply,Matrix.diagonal_apply_eq]
      exact Complex.ofRealCLM.contDiff.contDiffAt.comp (u,s) contDiffAt_snd
    · simp only [Matrix.scalar_apply,Matrix.diagonal_apply_ne _ h]
      exact contDiffAt_const
  unfold coneCharacteristicRealPart
  simp only [Matrix.eval_charpoly]
  change ContDiffAt ℝ n (fun p ↦ (B p).det.re) (u,s)
  have hDet : ContDiffAt ℝ n (fun p ↦ (B p).det) (u,s) := by
    simp only [Matrix.det_apply']
    exact ContDiffAt.sum fun σ _ ↦ (contDiffAt_const).mul
      (contDiffAt_prod fun i _ ↦ hEntry (σ i) i)
  exact Complex.reCLM.contDiff.contDiffAt.comp (u,s) hDet

private theorem coneCharacteristicRealPart_diagonal {k : ℕ} (a : Fin k → ℝ) (s : ℝ) :
    coneCharacteristicRealPart (Matrix.diagonal (fun i ↦ (a i : ℂ))) s = ∏ i, (s - a i) := by
  unfold coneCharacteristicRealPart
  rw [Matrix.charpoly_diagonal,Polynomial.eval_prod]
  simp only [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,← Complex.ofReal_sub,
    ← Complex.ofReal_prod,Complex.ofReal_re]

private theorem eval_charpoly_eq_zero_of_realPart_eq_zero {k : ℕ} {A : M[k]}
    (hA : A.IsHermitian) {s : ℝ} (h : coneCharacteristicRealPart A s = 0) :
    A.charpoly.eval (s : ℂ) = 0 := by
  have he : A.charpoly.eval (s : ℂ) = ((∏ i, (s - hA.eigenvalues i) : ℝ) : ℂ) := by
    rw [hA.charpoly_eq,Polynomial.eval_prod]
    simp only [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_sub,← Complex.ofReal_prod]
  rw [coneCharacteristicRealPart,he,Complex.ofReal_re] at h
  rw [he,h,Complex.ofReal_zero]

private theorem hasDerivAt_coneCharacteristicRealPart_diagonal {k : ℕ} (a : Fin k → ℝ) (i : Fin k) :
    HasDerivAt (coneCharacteristicRealPart (Matrix.diagonal (fun j ↦ (a j : ℂ))))
      (∏ j ∈ Finset.univ.erase i, (a i - a j)) (a i) := by
  let R (s : ℝ) := ∏ j ∈ Finset.univ.erase i, (s - a j)
  have hPoly : coneCharacteristicRealPart (Matrix.diagonal (fun j ↦ (a j : ℂ))) =
      fun s ↦ R s * (s - a i) := by
    funext s
    rw [coneCharacteristicRealPart_diagonal,Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have hR : DifferentiableAt ℝ R (a i) := by unfold R; fun_prop
  have ha := (hasDerivAt_id' (a i)).sub_const (a i)
  rw [hPoly]
  have h := hR.hasDerivAt.mul ha
  rw [sub_self,mul_zero,mul_one,zero_add] at h
  exact h

private theorem invertible_smul_id {c : ℝ} (hc : c ≠ 0) :
    (c • ContinuousLinearMap.id ℝ ℝ).IsInvertible := by
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := c⁻¹ • ContinuousLinearMap.id ℝ ℝ) ?_ ?_
  all_goals
    ext
    simp [hc]

set_option maxHeartbeats 1500000 in
theorem exists_smooth_crossoverConeEigenvalueBranches {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {k : ℕ} {A : E → M[k]} {u : E} {n : ℕ∞ω}
    (hn : n ≠ 0) (hA : ContDiffAt ℝ n A u) {a : Fin k → ℝ} (ha : Injective a)
    (hu : A u = Matrix.diagonal (fun i ↦ (a i : ℂ))) :
    ∃ e : Fin k → E → ℝ, (∀ i, e i u = a i) ∧ (∀ i, ContDiffAt ℝ n (e i) u) ∧
      (∀ᶠ z in 𝓝 u, ∀ i, (A z).IsHermitian → (A z).charpoly.eval (e i z : ℂ) = 0) := by
  let P (p : E × ℝ) := coneCharacteristicRealPart (A p.1) p.2
  let d (i : Fin k) := ∏ j ∈ Finset.univ.erase i, (a i - a j)
  have hd (i : Fin k) : d i ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    exact sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hj).1 (ha h).symm
  have hP (i : Fin k) : ContDiffAt ℝ n P (u,a i) := contDiffAt_coneCharacteristicRealPart hA
  have hP₀ (i : Fin k) : P (u,a i) = 0 := by
    change coneCharacteristicRealPart (A u) (a i) = 0
    rw [hu,coneCharacteristicRealPart_diagonal]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  have hInv (i : Fin k) : (fderiv ℝ P (u,a i) ∘L ContinuousLinearMap.inr ℝ E ℝ).IsInvertible := by
    have H : HasFDerivAt (fun s : ℝ ↦ (u,s)) (ContinuousLinearMap.inr ℝ E ℝ) (a i) := by
      exact (hasFDerivAt_const (𝕜 := ℝ) u (a i)).prodMk (hasFDerivAt_id (a i))
    have hDeriv₁ := ((hP i).differentiableAt hn).hasFDerivAt.comp (a i) H
    have hDeriv₂ : HasDerivAt (P ∘ Prod.mk u) (d i) (a i) := by
      change HasDerivAt (coneCharacteristicRealPart (A u)) (d i) (a i)
      rw [hu]
      exact hasDerivAt_coneCharacteristicRealPart_diagonal a i
    rw [← hDeriv₁.fderiv,hDeriv₂.hasFDerivAt.fderiv]
    convert invertible_smul_id (hd i) using 1
    ext
    simp [smul_eq_mul,mul_comm]
  let e (i : Fin k) := (hP i).implicitFunction hn (hInv i)
  refine ⟨e,fun i ↦ (hP i).implicitFunction_apply_self hn (hInv i),
    fun i ↦ (hP i).contDiffAt_implicitFunction hn (hInv i),?_⟩
  refine Filter.eventually_all.mpr fun i ↦ ((hP i).eventually_apply_implicitFunction hn (hInv i)).mono ?_
  intro z hz hHerm
  exact eval_charpoly_eq_zero_of_realPart_eq_zero hHerm (hz.trans (hP₀ i))

set_option maxHeartbeats 1500000 in
theorem contDiffAt_crossoverConeSortedLogSpectrum_of_simple_diagonal {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {k : ℕ} {A : E → M[k]} {u : E} {n : ℕ∞ω} (hn : n ≠ 0)
    (hA : ContDiffAt ℝ n A u) (hHerm : ∀ᶠ z in 𝓝 u, (A z).IsHermitian)
    {a : Fin k → ℝ} (ha : StrictMono a) (hpos : ∀ i, 0 < a i)
    (hu : A u = Matrix.diagonal (fun i ↦ (a i : ℂ))) :
    ContDiffAt ℝ n (fun z ↦ crossoverConeSortedLogSpectrum (A z)) u := by
  obtain ⟨e,hbase,hSmooth,hEval⟩ := exists_smooth_crossoverConeEigenvalueBranches hn hA ha.injective hu
  have hNearPos : ∀ᶠ z in 𝓝 u, ∀ i, 0 < e i z := by
    refine Filter.eventually_all.mpr fun i ↦ (hSmooth i).continuousAt.tendsto.eventually (Ioi_mem_nhds ?_)
    rw [hbase]
    exact hpos i
  have hNearMono : ∀ᶠ z in 𝓝 u, ∀ i j, i < j → e i z < e j z := by
    refine Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ ?_
    by_cases h : i < j
    · have he : e i u < e j u := by rw [hbase,hbase]; exact ha h
      exact ((hSmooth i).continuousAt.eventually_lt (hSmooth j).continuousAt he).mono fun _ hz _ ↦ hz
    · exact Filter.Eventually.of_forall fun _ hz ↦ (h hz).elim
  have hCd : ContDiffAt ℝ n (fun z i ↦ Real.log (e i z)) u :=
    contDiffAt_pi.mpr fun i ↦ (hSmooth i).log (by rw [hbase]; exact (hpos i).ne')
  refine hCd.congr_of_eventuallyEq ?_
  filter_upwards [hHerm,hEval,hNearPos,hNearMono] with z hzHerm hzEval hzPos hzMono
  let v (i : Fin k) := e i z
  let w (i : Fin k) : ℂ := v i
  have hv : StrictMono v := fun i j hij ↦ hzMono i j hij
  have hw : Injective w := Complex.ofReal_injective.comp hv.injective
  let q := (A z).charpoly
  let R := Finset.univ.val.map w
  have hR : R ≤ q.roots := by
    have hND : R.Nodup := Multiset.Nodup.map hw Finset.univ.nodup
    refine (Multiset.le_iff_subset hND).mpr ?_
    intro b hb
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hb
    exact (Polynomial.mem_roots (Matrix.charpoly_monic (A z)).ne_zero).mpr (hzEval i hzHerm)
  have hCard : q.roots.card ≤ R.card := by
    apply (Polynomial.card_roots' q).trans
    simp [q,R]
  have hRoots : q.roots = R := (Multiset.eq_of_le_of_card_le hR hCard).symm
  have hList : (q.roots.map (fun b ↦ Real.log b.re)).sort (· ≤ ·) =
      List.ofFn (fun i ↦ Real.log (v i)) := by
    rw [hRoots,Multiset.map_map]
    simp only [w,Function.comp_apply,Complex.ofReal_re,Fin.univ_val_map,Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp only [decide_eq_true_eq,← List.sortedLE_iff_pairwise]
    have hlog : Monotone (fun i ↦ Real.log (v i)) := fun i _ h ↦ Real.log_le_log (hzPos i) (hv.monotone h)
    exact hlog.sortedLE_ofFn
  ext i
  unfold crossoverConeSortedLogSpectrum
  change ((q.roots.map (fun b ↦ Real.log b.re)).sort (· ≤ ·)).getD i.val 0 = _
  rw [hList,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using i.isLt),List.getElem_ofFn]

end NHBandPoisson
