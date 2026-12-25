module

public import NHBandPoisson.VectorPolynomialInterpolation
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Integrated polynomial interpolation on parametrized intervals,
including portions of the unit circle used for the phase laws. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem continuous_vectorPolynomialEval {D : ℕ} (a : Fin (D+1) → E) :
    Continuous (vectorPolynomialEval a) :=
  continuous_finset_sum _ (fun j _ ↦ (continuous_id.pow j.val).smul continuous_const)

private theorem exists_mem_Icc_norm_le_setAverage (f : ℝ → ℝ) (hf : Continuous f)
    {u v : ℝ} (huv : u<v) :
    ∃ t∈Icc u v, f t≤(∫ x in Icc u v, f x)/(v-u) := by
  let I := Icc u v
  let μ := (volume : Measure ℝ).restrict I
  have hμ : μ ≠ 0 := by
    intro h
    have hMass : μ univ = ENNReal.ofReal (v-u) := by
      rw [Measure.restrict_apply_univ,Real.volume_Icc]
    simp [h] at hMass
    exact (not_le_of_gt huv) hMass
  have hInt : Integrable f μ := hf.continuousOn.integrableOn_compact isCompact_Icc
  have hNull : μ Iᶜ=0 := by simp [μ,I,Measure.restrict_apply]
  obtain ⟨t,ht,hfavg⟩ := exists_notMem_null_le_average hμ hInt hNull
  exact ⟨t,not_not.mp ht,by
    change f t≤⨍ x in I, f x at hfavg
    simpa only [setAverage_eq,Measure.real, I,Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr huv.le),smul_eq_mul,div_eq_inv_mul] using hfavg⟩

theorem norm_vectorPolynomialEval_le_integral_parametric {D : ℕ} (a : Fin (D+1) → E)
    (γ : ℝ → ℂ) (hγ : Continuous γ) {u v c : ℝ} (huv : u<v) (hc : 0<c)
    (hBound : ∀ x∈Icc u v, ‖γ x‖≤2)
    (hSep : ∀ x∈Icc u v, ∀ y∈Icc u v, c*|x-y|≤‖γ x-γ y‖)
    (z : ℂ) (hz : ‖z‖≤2) :
    ‖vectorPolynomialEval a z‖≤
      ((8*((D:ℝ)+1)/c)^D * (2*((D:ℝ)+1)^2))/(v-u)^(D+1) *
        ∫ x in Icc u v, ‖vectorPolynomialEval a (γ x)‖ := by
  let n : ℝ := (D:ℝ)+1
  let d : ℝ := (v-u)/(2*n)
  let f (x : ℝ) := ‖vectorPolynomialEval a (γ x)‖
  have hn : 0<n := by dsimp [n]; positivity
  have hd : 0<d := div_pos (sub_pos.mpr huv) (by positivity)
  have huv' : 2*n*d=v-u := by dsimp [d]; field_simp
  have hf : Continuous f := ((continuous_vectorPolynomialEval a).comp hγ).norm
  let l (j : Fin (D+1)) := u+2*(j.val:ℝ)*d
  let r (j : Fin (D+1)) := l j+d
  have hWithin (j : Fin (D+1)) : Icc (l j) (r j) ⊆ Icc u v := by
    apply Icc_subset_Icc
    · dsimp [l]
      exact le_add_of_nonneg_right (by positivity)
    · have hj : (j.val:ℝ)+1≤n := by
        dsimp [n]
        exact_mod_cast j.isLt
      dsimp [r,l]
      nlinarith [mul_le_mul_of_nonneg_right hj hd.le]
  have hPick (j : Fin (D+1)) : ∃ t∈Icc (l j) (r j),
      f t≤(∫ x in Icc u v, f x)/d := by
    obtain ⟨t,ht,havg⟩ := exists_mem_Icc_norm_le_setAverage f hf
      (show l j<r j from lt_add_of_pos_right _ hd)
    refine ⟨t,ht,havg.trans ?_⟩
    rw [show r j-l j=d by dsimp [r]; ring]
    apply div_le_div_of_nonneg_right _ hd.le
    exact setIntegral_mono_set
      (hf.continuousOn.integrableOn_compact isCompact_Icc)
      (ae_of_all _ (fun x ↦ norm_nonneg (vectorPolynomialEval a (γ x))))
      (Filter.Eventually.of_forall (hWithin j))
  choose t ht htVal using hPick
  have hNodes (i j : Fin (D+1)) (hij : i<j) : d≤t j-t i := by
    have hi := (ht i).2
    have hj := (ht j).1
    have hIdx : (i.val:ℝ)+1≤j.val := by exact_mod_cast hij
    dsimp [r,l] at hi hj
    nlinarith [mul_le_mul_of_nonneg_right hIdx hd.le]
  have hSpace (i j : Fin (D+1)) (hij : i≠j) : c*d≤‖γ (t i)-γ (t j)‖ := by
    refine (mul_le_mul_of_nonneg_left ?_ hc.le).trans
      (hSep _ (hWithin _ (ht i)) _ (hWithin _ (ht j)))
    rcases lt_or_gt_of_ne hij with hij' | hji'
    · exact (hNodes i j hij').trans (by simpa only [neg_sub] using neg_le_abs (t i-t j))
    · exact (hNodes j i hji').trans (le_abs_self _)
  have hCoefficient :
      (4/(c*d))^D * (n*((∫ x in Icc u v, f x)/d)) =
        ((8*((D:ℝ)+1)/c)^D*(2*((D:ℝ)+1)^2))/(v-u)^(D+1) *
          ∫ x in Icc u v, f x := by
    have hne := (sub_pos.mpr huv).ne'
    dsimp [d,n]
    rw [show 4/(c*((v-u)/(2*((D:ℝ)+1))))=
        (8*((D:ℝ)+1)/c)/(v-u) by field_simp; ring,div_pow,pow_succ]
    field_simp
    <;> ring
  calc
    _ ≤ (4/(c*d))^D * ∑ j, f (t j) :=
      norm_vectorPolynomialEval_le_of_separated a (γ ∘ t)
        (fun j ↦ hBound _ (hWithin _ (ht j))) (mul_pos hc hd) hSpace z hz
    _ ≤ (4/(c*d))^D * (n*((∫ x in Icc u v, f x)/d)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        _ ≤ ∑ _ : Fin (D+1), (∫ x in Icc u v, f x)/d :=
          Finset.sum_le_sum (fun j _ ↦ htVal j)
        _ = _ := by simp [n]
    _ = _ := hCoefficient

end NHBandPoisson
