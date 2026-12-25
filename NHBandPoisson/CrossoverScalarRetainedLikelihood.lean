module

public import NHBandPoisson.CrossoverScalarLikelihoodVolume

/-! The edge action on the retained coordinates is unaffected by
the independent coordinates used to complete its Gaussian precision. -/

@[expose] public noncomputable section

open MeasureTheory Matrix WithLp
open scoped BigOperators ENNReal

namespace NHBandPoisson

local notation "V" n => EuclideanSpace ℝ (Fin n × Unit)
local notation "E" => EuclideanSpace ℝ (Fin 2 × Unit)

/-- Read the scalar array in the unit-indexed edge-coordinate space. -/
def crossoverScalarWithUnit {n : ℕ} (x : Fin n → ℝ) : V n :=
  toLp 2 (x ∘ Prod.fst)

private theorem measurable_crossoverScalarWithUnit {n : ℕ} :
    Measurable (crossoverScalarWithUnit (n := n)) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin n × Unit ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)

theorem ginibreAdjacentSumOn_eq_of_crossoverRetained {n : ℕ} (e : Equiv.Perm (Fin n))
    (D I : Finset (Fin n)) (hI : ∀ i ∈ I, i ∉ D ∧ e.symm i ∉ D)
    (f : E → ℝ) {x y : V n} (hxy : ∀ i ∉ D, x (i, ())=y (i, ())) :
    ginibreAdjacentSumOn I e f x = ginibreAdjacentSumOn I e f y := by
  unfold ginibreAdjacentSumOn
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  apply PiLp.ext
  rintro ⟨j, u⟩
  have hu : u=() := Subsingleton.elim _ _
  subst u
  simp only [ginibreAdjacentCoordinateMap,gaussianCoordinateMap_apply,ginibreAdjacentCoordinateIndex]
  split_ifs
  · exact hxy i (hI i hi).1
  · exact hxy (e.symm i) (hI i hi).2

theorem mul_lintegral_crossoverRetainedScalarLikelihood_le_completed {n : ℕ}
    (D : Finset (Fin n)) {q c W B : ℝ} (hW : 0 < W) (hB : 0 ≤ B)
    (G : (V n) → ℝ) (hG : Measurable G)
    (hRet : ∀ x y : V n, (∀ i ∉ D, x (i, ())=y (i, ())) → G x=G y) :
    let A := (crossoverDefectPrecision q c D).submatrix (Prod.fst : Fin n × Unit → Fin n) Prod.fst
    let A₀ := crossoverDefectRetainedPrecision q c D
    let b := ENNReal.ofReal (Real.sqrt (Real.pi/W))^D.card
    b * (∫⁻ y : {i : Fin n // i ∉ D} → ℝ, ENNReal.ofReal (Real.exp
      (-W*(y ⬝ᵥ A₀ *ᵥ y)+(∑ i, (B*|y i|+B*(y i)^2))+
        G (crossoverScalarWithUnit (crossoverDefectRetainedVector D y))))) ≤
      ∫⁻ x : Fin n × Unit → ℝ, ENNReal.ofReal (Real.exp
        (-W*(x ⬝ᵥ A *ᵥ x)+(∑ i, (B*|x i|+B*(x i)^2))+G (toLp 2 x))) := by
  intro A A₀ b
  let Good := {i : Fin n // i ∉ D}
  let M := crossoverDefectPrecision q c D
  let g (t : ℝ) := B*|t|+B*t^2
  let U (y : Good → ℝ) := crossoverDefectRetainedVector D y
  let F (y : Good → ℝ) :=
    ENNReal.ofReal (Real.exp ((∑ i, g (y i))+G (crossoverScalarWithUnit (U y))))
  have hF : Measurable F := by
    have hg : Continuous g := by unfold g; fun_prop
    unfold F
    exact (Real.continuous_exp.measurable.comp
      ((Finset.measurable_fun_sum _ fun i _ ↦ hg.measurable.comp (measurable_pi_apply i)).add
        (hG.comp (measurable_crossoverScalarWithUnit.comp
          (measurable_crossoverDefectRetainedVector D))))).ennreal_ofReal
  let f (x : Fin n → ℝ) :=
    ENNReal.ofReal (Real.exp (-W*(x ⬝ᵥ M *ᵥ x)+(∑ i, g (x i))+G (crossoverScalarWithUnit x)))
  have hf : Measurable f := by
    have hg : Continuous g := by unfold g; fun_prop
    have hQ : Continuous (fun x : Fin n → ℝ ↦ -W*(x ⬝ᵥ M *ᵥ x)) := by
      unfold dotProduct Matrix.mulVec
      fun_prop
    unfold f
    exact (Real.continuous_exp.measurable.comp
      ((hQ.measurable.add (Finset.measurable_fun_sum _ fun i _ ↦
        hg.measurable.comp (measurable_pi_apply i))).add
          (hG.comp measurable_crossoverScalarWithUnit))).ennreal_ofReal
  have hRed (y : Good → ℝ) :
      ENNReal.ofReal (Real.exp (-W*(U y ⬝ᵥ M *ᵥ U y))) * F y =
        ENNReal.ofReal (Real.exp (-W*(y ⬝ᵥ A₀ *ᵥ y)+(∑ i, g (y i))+
          G (crossoverScalarWithUnit (U y)))) := by
    unfold F
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add,← add_assoc,
      crossoverDefectRetainedPrecision_form q c D y]
  have hMark := lintegral_crossoverDefectPrecision_completed_marked q c D hW F hF
  change (∫⁻ x : Fin n → ℝ, ENNReal.ofReal (Real.exp (-W*(x ⬝ᵥ M *ᵥ x))) *
    F (fun i ↦ x i.val)) = b * (∫⁻ y : Good → ℝ,
      ENNReal.ofReal (Real.exp (-W*(U y ⬝ᵥ M *ᵥ U y))) * F y) at hMark
  simp_rw [hRed] at hMark
  refine hMark.symm.le.trans ((lintegral_mono (g := f) fun x ↦ ?_).trans ?_)
  · have hGx : G (crossoverScalarWithUnit (U (fun i ↦ x i.val))) =
        G (crossoverScalarWithUnit x) := by
      apply hRet
      intro i hi
      change U (fun j ↦ x j.val) i = x i
      simp only [U,crossoverDefectRetainedVector,dite_eq_right hi]
    unfold F f
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add,← add_assoc,hGx]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have h := sum_crossoverDefect_compl D (fun i ↦ g (x i))
    rw [h]
    have hNonneg : 0 ≤ ∑ i : {i : Fin n // i ∈ D}, g (x i.val) :=
      Finset.sum_nonneg fun i _ ↦ by unfold g; positivity
    linarith only [hNonneg]
  · let p : Fin n × Unit ≃ Fin n := Equiv.prodUnique _ Unit
    let T := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) p
    have hMP : MeasurePreserving T volume volume := volume_measurePreserving_piCongrLeft _ p
    rw [← hMP.lintegral_comp hf]
    apply lintegral_mono
    intro x
    have hRead (i : Fin n × Unit) : T x i.1 = x i := by
      exact MeasurableEquiv.piCongrLeft_apply_apply p (β := fun _ ↦ ℝ) x i
    have hQ : x ⬝ᵥ A *ᵥ x = (T x) ⬝ᵥ M *ᵥ (T x) := by
      change x ⬝ᵥ (M.submatrix p p) *ᵥ x = _
      have he : T x=x ∘ p.symm := funext fun i ↦ by
        have h := hRead (p.symm i)
        change T x (p (p.symm i))=x (p.symm i) at h
        simpa only [Function.comp_apply,p.apply_symm_apply] using h
      rw [Matrix.submatrix_mulVec_equiv,he,dotProduct_comm x,← dotProduct_comp_equiv_symm,
        dotProduct_comm]
    have hSum : (∑ i, g (T x i)) = ∑ i : Fin n × Unit, g (x i) := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_unique]
      exact Finset.sum_congr rfl fun i _ ↦ congrArg g (hRead (i,()))
    have hLp : crossoverScalarWithUnit (T x)=toLp 2 x := by
      apply WithLp.ofLp_injective
      funext i
      exact hRead i
    change f (T x) ≤ _
    rw [show f (T x) = ENNReal.ofReal (Real.exp (-W*(x ⬝ᵥ A *ᵥ x)+
      (∑ i : Fin n × Unit, g (x i))+G (toLp 2 x))) by unfold f; rw [← hQ,hSum,hLp]]

/-- The positive and compact likelihoods on the free retained
coordinates, after multiplying by the removed Gaussian volumes,
are both bounded in units of the original pinned scalar Gaussian. -/
theorem exists_crossoverRetainedScalarLikelihood_pinned_bounds {δ c P B : ℝ}
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hc : 0 < c) (hc₁ : c ≤ 1) (hP : 0 < P) (hB₀ : 0 ≤ B) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ {n : ℕ} (e : Equiv.Perm (Fin (n+1))), (∀ i,e.symm i ≠ i) →
        ∀ {q W ε : ℝ}, 0 ≤ q → q ≤ 1-δ → 0 < W →
          4*B ≤ Real.sqrt W → 2 ≤ min (δ/9) c * Real.sqrt W → 0 < ε → ε ≤ r →
        ∀ (D I : Finset (Fin (n+1))), (∀ i ∈ I, i ∉ D ∧ e.symm i ∉ D) →
        ∀ (s : ℝ), |s| ≤ P*W →
        let A₀ := crossoverDefectRetainedPrecision q c D
        let F₀ := ginibreAdjacentSumOn I e (crossoverPositiveScalarRemainder q ∘ ginibreEuclideanClip ε)
        let F₁ := ginibreAdjacentSumOn I e (crossoverCompactScalarRemainder q ∘ ginibreEuclideanClip ε)
        let b := ENNReal.ofReal (Real.sqrt (Real.pi/W))^D.card
        let K := ENNReal.ofReal (Real.sqrt ((min (δ/9) c)⁻¹ ^ (3*D.card)))
        let R := ENNReal.ofReal (Real.sqrt (3 * Real.pi * ((n+1:ℕ):ℝ) / (W * (1-q))))
        let U := ENNReal.ofReal (Real.exp (C*(((n+1:ℕ):ℝ)/W+((n+1:ℕ):ℝ)/Real.sqrt W))) * K * R *
          ∫⁻ y : Fin n → ℝ, ginibreScalarTangentFreeWeight q W y
        ∀ F : (V (n+1)) → ℝ, (F = F₀ ∨ F = F₁) →
          b * (∫⁻ y : {i : Fin (n+1) // i ∉ D} → ℝ, ENNReal.ofReal (Real.exp
            (-W*(y ⬝ᵥ A₀ *ᵥ y)+(∑ i, (B*|y i|+B*(y i)^2))+
              s*F (crossoverScalarWithUnit (crossoverDefectRetainedVector D y))))) ≤ U := by
  obtain ⟨r,C,hr,hC,H⟩ := exists_crossoverCompletedScalarLikelihood_pinned_bounds (B := B)
    hδ hδ₁ hc hc₁ hP
  refine ⟨r,C,hr,hC,?_⟩
  intro n e he q W ε hq hBulk hW hB hWidth hε hCut D I hI s hs A₀ F₀ F₁ b K R U F hF
  have hMeas (f : E → ℝ) (hf : Measurable f) :
      Measurable (ginibreAdjacentSumOn I e (f ∘ ginibreEuclideanClip ε)) :=
    Finset.measurable_fun_sum _ fun i _ ↦ hf.comp
      ((contDiff_ginibreEuclideanClip ε).continuous.measurable.comp
        (ginibreAdjacentCoordinateMap e i).continuous.measurable)
  have hG : Measurable (fun x ↦ s*F x) := by
    apply Measurable.const_mul _ s
    rcases hF with rfl | rfl
    · exact hMeas _ (measurable_crossoverPositiveScalarRemainder q)
    · exact hMeas _ (measurable_crossoverCompactScalarRemainder q)
  have hRet (x y : V (n+1)) (hxy : ∀ i ∉ D, x (i, ())=y (i, ())) : s*F x=s*F y := by
    apply congrArg (s*·)
    rcases hF with rfl | rfl <;> exact ginibreAdjacentSumOn_eq_of_crossoverRetained e D I hI _ hxy
  exact (mul_lintegral_crossoverRetainedScalarLikelihood_le_completed D hW hB₀
    (fun x ↦ s*F x) hG hRet).trans (H e he hq hBulk hW hB hWidth hε hCut D I s hs F hF)

end NHBandPoisson
