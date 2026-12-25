module

public import NHBandPoisson.GinibreNearestQUEFromDisks
public import NHBandPoisson.GinibreEigenlineMicroscopicMassTail

/-! Both errors in Corollary 1.6 are tight on the wide-band scale
for the right and left eigenlines of any fixed number of nearest eigenvalues. -/

@[expose] public noncomputable section

open Matrix Filter MeasureTheory Metric Set
open scoped Topology ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

def ginibreQUEGoodProjectors {W L : ℕ} (A : BandMatrix W L) (r : ℝ) : Set (BandMatrix W L) :=
  {P | ginibreEigenlineBlockMassDeviation P≤r ∧
    |ginibreEigenlineHermitianForm A P-A.trace.re/((W*L:ℕ):ℝ)|≤r}

private theorem eigenlineWindowFailures_inter_subset {W L : ℕ}
    (B : Set ℂ) (S T : Set (BandMatrix W L)) :
    eigenlineWindowFailures B (S∩T)⊆eigenlineWindowFailures B S∪eigenlineWindowFailures B T := by
  intro A h
  rcases h with ⟨j,hj,hST⟩|⟨j,hj,hST⟩
  · change ¬ ((indexedRightEigenpair j A).2∈S ∧ (indexedRightEigenpair j A).2∈T) at hST
    rcases not_and_or.mp hST with hS|hT
    · exact Or.inl (Or.inl ⟨j,hj,hS⟩)
    · exact Or.inr (Or.inl ⟨j,hj,hT⟩)
  · change ¬ ((indexedLeftEigenpair j A).2∈S ∧ (indexedLeftEigenpair j A).2∈T) at hST
    rcases not_and_or.mp hST with hS|hT
    · exact Or.inl (Or.inr ⟨j,hj,hS⟩)
    · exact Or.inr (Or.inr ⟨j,hj,hT⟩)

set_option maxHeartbeats 9200000 in
theorem ginibreMicroscopicQUE_tight {w l : ℕ→ℕ} {δ : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1)
    (hWide : Tendsto (fun n ↦ ((1+w n:ℕ):ℝ)/ginibreUnfoldingScale (1+w n) (l n+1)) atTop atTop)
    (hL : ∀ᶠ n in atTop,3≤l n+1)
    (A : ∀ n,BandMatrix (1+w n) (l n+1)) (hA : ∀ n,(A n).IsHermitian) (hC : ∀ n,‖A n‖≤1)
    (R : ℝ) (hR : 0<R) {ε : ℝ} (hε : 0<ε) :
    ∃ t>0,∀ᶠ n in atTop,∀ a∈bulk δ,
      (matrixLaw (1+w n) (l n+1)).real
        (eigenlineWindowFailures (closedBall a (R/ginibreUnfoldingScale (1+w n) (l n+1)))
          (ginibreQUEGoodProjectors (A n) (t*Real.sqrt ((l n+1:ℝ)/(1+w n:ℕ)))))≤ε := by
  obtain ⟨W₁,η₁,C₁,hη₁,hC₁,H₁⟩ := exists_measure_ginibreMicroscopicDiskMassFailures_le hδ hδ' 2
  obtain ⟨W₂,η₂,C₂,hη₂,hC₂,H₂⟩ := exists_measure_ginibreMicroscopicDiskHermitianFailures_le hδ hδ' 0
  let K := 2*(Real.pi*R^2)*(C₁.toReal+C₂.toReal)
  let t := 1+K/ε
  have hK : 0≤K := by unfold K; positivity
  have ht : 0<t := by unfold t; positivity
  have ht₁ : 1≤t := by unfold t; linarith only [div_nonneg hK hε.le]
  have hFinal : K*(t^2)⁻¹≤ε := by
    rw [← div_eq_mul_inv]
    apply (div_le_iff₀ (pow_pos ht 2)).mpr
    have h₀ : K≤ε*t := by
      have h : ε*(K/ε)=K := by field_simp
      unfold t
      nlinarith only [h,hε.le]
    have H := le_mul_of_one_le_right ht.le ht₁
    rw [← pow_two] at H
    exact h₀.trans (mul_le_mul_of_nonneg_left H hε.le)
  obtain ⟨k,hk⟩ := exists_nat_ge ((8*R/δ)^2)
  let H := max (max W₁ W₂) (k+1)
  have hWidth := eventually_large_ringGinibreWidth hWide (hL.mono fun _ h ↦ by omega) (k:=H)
    (by unfold H; omega)
  let η := min η₁ η₂
  have hη : 0<η := lt_min hη₁ hη₂
  have hLim := tendsto_ginibreCorrelationErrorScale_zero (fun n ↦ 1+w n) (fun n ↦ l n+1) hWide
  have hSmall := hLim.eventually (gt_mem_nhds (Real.sqrt_pos.mpr hη))
  refine ⟨t,ht,?_⟩
  filter_upwards [hWidth,hL,hSmall] with n hW hL' hSmall' a ha
  let W := 1+w n
  let L := l n+1
  let N := W*L
  let μ := matrixLaw W L
  let B := closedBall a (R/Real.sqrt (N:ℝ))
  let s := Real.sqrt ((l n+1:ℝ)/W)
  have hη' : (l n+1:ℝ)/W≤η := by
    rw [ginibreCorrelationErrorScale_eq_sqrt_ratio hW.1] at hSmall'
    apply le_of_not_gt
    intro h
    exact (not_lt_of_ge (Real.sqrt_le_sqrt h.le)) (by
      simpa only [W,Nat.cast_succ] using hSmall')
  have hR' : R/Real.sqrt (N:ℝ)≤δ/8 := by
    have hs : 0<Real.sqrt (N:ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.mul_pos hW.1 hW.2.1))
    have hkW : k≤W := (Nat.le_succ _).trans ((le_max_right _ _).trans hW.2.2)
    have hWN : W≤N := Nat.le_mul_of_pos_right _ hW.2.1
    have hSq : (8*R/δ)^2≤(N:ℝ) := hk.trans (by exact_mod_cast hkW.trans hWN)
    have hRoot : 8*R/δ≤Real.sqrt (N:ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0≤8*R/δ)]
      exact Real.sqrt_le_sqrt hSq
    have h := (div_le_iff₀ hδ).mp hRoot
    exact (div_le_iff₀ hs).mpr (by linarith only [h])
  have hM := H₁ hL' ((le_max_left _ _).trans ((le_max_left _ _).trans hW.2.2))
    (hη'.trans (min_le_left _ _)) ha hR.le hR' ht
  have hQ := H₂ hL' ((le_max_right _ _).trans ((le_max_left _ _).trans hW.2.2))
    (hη'.trans (min_le_right _ _)) ha hR.le (A n) (hA n) (hC n) hR' ht
  let S := {P : BandMatrix W L | ginibreEigenlineBlockMassDeviation P≤t*s}
  let T := {P : BandMatrix W L | |ginibreEigenlineHermitianForm (A n) P-(A n).trace.re/(N:ℝ)|≤t*s}
  let D (C : ℝ≥0∞) := 2*(ENNReal.ofReal (Real.pi*R^2)*C)*(ENNReal.ofReal (t^2))⁻¹
  have hD (C : ℝ≥0∞) (hC : C≠⊤) : D C≠⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC))
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr (pow_pos ht 2)))
  have hDR (C : ℝ≥0∞) : (D C).toReal=2*(Real.pi*R^2)*C.toReal*(t^2)⁻¹ := by
    simp only [D,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofReal (by positivity : 0≤Real.pi*R^2),
      ENNReal.toReal_ofReal (sq_nonneg t),ENNReal.toReal_ofNat,mul_assoc]
  have hM' : μ.real (eigenlineWindowFailures B S)≤(D C₁).toReal := ENNReal.toReal_mono (hD C₁ hC₁) hM
  have hQ' : μ.real (eigenlineWindowFailures B T)≤(D C₂).toReal := ENNReal.toReal_mono (hD C₂ hC₂) hQ
  change μ.real (eigenlineWindowFailures B (S∩T))≤ε
  refine ((measureReal_mono (eigenlineWindowFailures_inter_subset B S T)).trans
    ((measureReal_union_le _ _).trans (add_le_add hM' hQ'))).trans ?_
  have hEq : (D C₁).toReal+(D C₂).toReal=K*(t^2)⁻¹ := by
    rw [hDR,hDR]
    unfold K
    ring
  rw [hEq]
  exact hFinal

theorem ginibreNearestQUE_tight {w l : ℕ→ℕ} {δ : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1)
    (hWide : Tendsto (fun n ↦ ((1+w n:ℕ):ℝ)/ginibreUnfoldingScale (1+w n) (l n+1)) atTop atTop)
    (hL : ∀ᶠ n in atTop,3≤l n+1)
    (A : ∀ n,BandMatrix (1+w n) (l n+1)) (hA : ∀ n,(A n).IsHermitian) (hC : ∀ n,‖A n‖≤1) (m : ℕ) :
    ∀ ε>0,∃ t>0,∀ᶠ n in atTop,∀ a∈bulk δ,
      (matrixLaw (1+w n) (l n+1)).real (ginibreNearestEigenlineFailures m a
        (ginibreQUEGoodProjectors (A n) (t*Real.sqrt ((l n+1:ℝ)/(1+w n:ℕ)))))≤ε := by
  exact ginibreNearestEigenlines_tight_of_disk_tight hδ hδ' hWide hL m
    (fun n _ t ↦ ginibreQUEGoodProjectors (A n) (t*Real.sqrt ((l n+1:ℝ)/(1+w n:ℕ))))
    (fun R hR _ hε ↦ ginibreMicroscopicQUE_tight hδ hδ' hWide hL A hA hC R hR hε)

end NHBandPoisson
