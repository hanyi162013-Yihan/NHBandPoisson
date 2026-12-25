module

public import NHBandPoisson.CrossoverScalarRetainedLikelihood
public import NHBandPoisson.CrossoverDefectDroppedCoordinate

/-! The retained Gaussian volumes and integrated defect penalties
in Section 16 share the same pair volume, including the one omitted
coordinate in each scalar array. -/

@[expose] public noncomputable section

open MeasureTheory Matrix
open scoped BigOperators ENNReal

namespace NHBandPoisson

def crossoverRetainedScalarLikelihood {n : ℕ} (q c W B s : ℝ)
    (D : Finset (Fin n)) (F : EuclideanSpace ℝ (Fin n × Unit) → ℝ) : ℝ≥0∞ :=
  ∫⁻ y : {i : Fin n // i ∉ D} → ℝ, ENNReal.ofReal (Real.exp
    (-W*(y ⬝ᵥ crossoverDefectRetainedPrecision q c D *ᵥ y)+
      (∑ i, (B*|y i|+B*(y i)^2))+
      s*F (crossoverScalarWithUnit (crossoverDefectRetainedVector D y))))

def crossoverDroppedDefectCoordinateMass {n : ℕ} (D : Finset (Fin n)) (i : Fin n)
    (a B ε : ℝ) : ℝ≥0∞ :=
  crossoverDefectCoordinateIntegral (D.erase i) a B ε *
    ENNReal.ofReal (crossoverDroppedDefectWeight a B ε (i ∈ D))

theorem exists_crossoverScalarTwoEnergyDefectLikelihood_product_le {δ c a P B : ℝ}
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hc : 0 < c) (hc₁ : c ≤ 1) (ha : 0 < a)
    (hP : 0 < P) (hB : 0 ≤ B) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ {n : ℕ} (e : Equiv.Perm (Fin (n+1))), (∀ i,e.symm i ≠ i) →
        ∀ {q q' W ε : ℝ}, 0≤q → q≤1-δ → 0≤q' → q'≤1-δ → 1≤W → B ≤ a*W →
          4*B ≤ Real.sqrt W → 2 ≤ min (δ/9) c * Real.sqrt W → 0 < ε → ε ≤ r →
        ∀ (D : Finset (Fin (n+1))) (i : Fin (n+1)),
        let E := insert i D
        ∀ (I : Finset (Fin (n+1))), (∀ j ∈ I, j ∉ E ∧ e.symm j ∉ E) →
        ∀ (s₀ s₁ : ℝ), |s₀| ≤ P*W → |s₁| ≤ P*W →
        let F₀ := ginibreAdjacentSumOn I e (crossoverPositiveScalarRemainder q ∘ ginibreEuclideanClip ε)
        let F₁ := ginibreAdjacentSumOn I e (crossoverCompactScalarRemainder q' ∘ ginibreEuclideanClip ε)
        let K := ENNReal.ofReal (Real.sqrt ((min (δ/9) c)⁻¹ ^ (3*E.card)))
        let R := ENNReal.ofReal (Real.sqrt (3 * Real.pi * ((n+1:ℕ):ℝ) / (W * (1-max q q'))))
        let Z₀ := ∫⁻ y : Fin n → ℝ, ginibreScalarTangentFreeWeight q W y
        let Z₁ := ∫⁻ y : Fin n → ℝ, ginibreScalarTangentFreeWeight q' W y
        let U₀ := ENNReal.ofReal (Real.exp (C*(((n+1:ℕ):ℝ)/W+((n+1:ℕ):ℝ)/Real.sqrt W))) * K * R * Z₀
        let U₁ := ENNReal.ofReal (Real.exp (C*(((n+1:ℕ):ℝ)/W+((n+1:ℕ):ℝ)/Real.sqrt W))) * K * R * Z₁
        let C₀ := max 1 (2 * (Real.exp B * (Real.sqrt (Real.pi/a)+2/a))^2/Real.pi)
        crossoverRetainedScalarLikelihood q c W B s₀ E F₀ *
          crossoverRetainedScalarLikelihood q' c W B s₁ E F₁ *
          crossoverDroppedDefectCoordinateMass D i (a*W) B ε ≤
          (U₀*U₁) * ENNReal.ofReal
            ((W/Real.pi)*Real.exp (2*B)*(C₀*Real.exp (-a*min (ε^2) ε*W))^D.card) := by
  obtain ⟨r,C,hr,hC,H⟩ := exists_crossoverRetainedScalarLikelihood_pinned_bounds
    hδ hδ₁ hc hc₁ hP hB
  refine ⟨r,C,hr,hC,?_⟩
  intro n e he q q' W ε hq hBulk hq' hBulk' hW hBa hWidth₁ hWidth₂ hε hCut D i E I hI s₀ s₁ hs₀ hs₁ F₀ F₁ K R Z₀ Z₁ U₀ U₁ C₀
  have hW' : 0 < W := zero_lt_one.trans_le hW
  let b := ENNReal.ofReal (Real.sqrt (Real.pi/W))^E.card
  let J₀ := crossoverRetainedScalarLikelihood q c W B s₀ E F₀
  let J₁ := crossoverRetainedScalarLikelihood q' c W B s₁ E F₁
  let N := crossoverDefectCoordinateIntegral (D.erase i) (a*W) B ε
  let F := crossoverDroppedDefectWeight (a*W) B ε (i ∈ D)
  let d := N.toReal*F/(Real.pi/W)^E.card
  let L : ℝ := ((n+1:ℕ):ℝ)
  let R' (u : ℝ) := Real.sqrt (3*Real.pi*L/(W*(1-u)))
  let M := ENNReal.ofReal (Real.exp (C*(L/W+L/Real.sqrt W)))
  have hOne : 0<1-max q q' := sub_pos.mpr ((max_le hBulk hBulk').trans_lt (sub_lt_self _ hδ))
  have hR (u : ℝ) (hu : u≤max q q') : ENNReal.ofReal (R' u)≤R := by
    apply ENNReal.ofReal_le_ofReal
    apply Real.sqrt_le_sqrt
    refine div_le_div_of_nonneg_left (by positivity : 0≤3*Real.pi*L) (mul_pos hW' hOne) ?_
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hu 1) hW'.le
  have h₀ : b*J₀≤U₀ := by
    have h := H e he hq hBulk hW' hWidth₁ hWidth₂ hε hCut E I hI s₀ hs₀ F₀ (Or.inl rfl)
    change b*J₀≤M*K*ENNReal.ofReal (R' q)*Z₀ at h
    exact h.trans (mul_le_mul' (mul_le_mul' le_rfl (hR q (le_max_left _ _))) le_rfl)
  have h₁ : b*J₁≤U₁ := by
    have h := H e he hq' hBulk' hW' hWidth₁ hWidth₂ hε hCut E I hI s₁ hs₁ F₁ (Or.inr rfl)
    change b*J₁≤M*K*ENNReal.ofReal (R' q')*Z₁ at h
    exact h.trans (mul_le_mul' (mul_le_mul' le_rfl (hR q' (le_max_right _ _))) le_rfl)
  have hN : N ≠ ⊤ := by
    have h := setLIntegral_crossoverDefectProductWeight_scaled_le
      (I := D.erase i) ha hW hB hBa hε.le
    dsimp only at h
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) h
  have hF : 0 ≤ F := Real.exp_nonneg _
  have hb₂ : b*b = ENNReal.ofReal ((Real.pi/W)^E.card) := by
    unfold b
    rw [← mul_pow,← ENNReal.ofReal_mul (Real.sqrt_nonneg _),← pow_two,
      Real.sq_sqrt (by positivity),ENNReal.ofReal_pow (by positivity)]
  have hFactor : N*ENNReal.ofReal F = (b*b)*ENNReal.ofReal d := by
    rw [← ENNReal.ofReal_toReal hN,← ENNReal.ofReal_mul ENNReal.toReal_nonneg,hb₂,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold d
    field_simp
  have hd : d ≤ (W/Real.pi)*Real.exp (2*B)*(C₀*Real.exp (-a*min (ε^2) ε*W))^D.card :=
    crossoverDefectCoordinateIntegral_dropped_normalized_le D i ha hW hB hBa hε.le
  change J₀*J₁*(N*ENNReal.ofReal F) ≤ _
  rw [hFactor,← mul_assoc,mul_mul_mul_comm J₀ J₁ b b,mul_comm J₀ b,mul_comm J₁ b]
  exact mul_le_mul' (mul_le_mul' h₀ h₁) (ENNReal.ofReal_le_ofReal hd)

theorem exists_crossoverScalarDefectLikelihood_product_le {δ c a P B : ℝ}
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hc : 0 < c) (hc₁ : c ≤ 1) (ha : 0 < a)
    (hP : 0 < P) (hB : 0 ≤ B) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ {n : ℕ} (e : Equiv.Perm (Fin (n+1))), (∀ i,e.symm i ≠ i) →
        ∀ {q W ε : ℝ}, 0 ≤ q → q ≤ 1-δ → 1 ≤ W → B ≤ a*W →
          4*B ≤ Real.sqrt W → 2 ≤ min (δ/9) c * Real.sqrt W → 0 < ε → ε ≤ r →
        ∀ (D : Finset (Fin (n+1))) (i : Fin (n+1)),
        let E := insert i D
        ∀ (I : Finset (Fin (n+1))), (∀ j ∈ I, j ∉ E ∧ e.symm j ∉ E) →
        ∀ (s₀ s₁ : ℝ), |s₀| ≤ P*W → |s₁| ≤ P*W →
        let F₀ := ginibreAdjacentSumOn I e (crossoverPositiveScalarRemainder q ∘ ginibreEuclideanClip ε)
        let F₁ := ginibreAdjacentSumOn I e (crossoverCompactScalarRemainder q ∘ ginibreEuclideanClip ε)
        let K := ENNReal.ofReal (Real.sqrt ((min (δ/9) c)⁻¹ ^ (3*E.card)))
        let R := ENNReal.ofReal (Real.sqrt (3 * Real.pi * ((n+1:ℕ):ℝ) / (W * (1-q))))
        let Z := ∫⁻ y : Fin n → ℝ, ginibreScalarTangentFreeWeight q W y
        let U := ENNReal.ofReal (Real.exp (C*(((n+1:ℕ):ℝ)/W+((n+1:ℕ):ℝ)/Real.sqrt W))) * K * R * Z
        let C₀ := max 1 (2 * (Real.exp B * (Real.sqrt (Real.pi/a)+2/a))^2/Real.pi)
        crossoverRetainedScalarLikelihood q c W B s₀ E F₀ *
          crossoverRetainedScalarLikelihood q c W B s₁ E F₁ *
          crossoverDroppedDefectCoordinateMass D i (a*W) B ε ≤
          U^2 * ENNReal.ofReal
            ((W/Real.pi)*Real.exp (2*B)*(C₀*Real.exp (-a*min (ε^2) ε*W))^D.card) := by
  obtain ⟨r,C,hr,hC,H⟩ := exists_crossoverScalarTwoEnergyDefectLikelihood_product_le hδ hδ₁ hc hc₁ ha hP hB
  refine ⟨r,C,hr,hC,?_⟩
  intro n e he q W ε hq hBulk hW hBa hWidth₁ hWidth₂ hε hCut D i E I hI s₀ s₁ hs₀ hs₁
  simpa only [max_self,pow_two] using
    H e he hq hBulk hq hBulk hW hBa hWidth₁ hWidth₂ hε hCut D i I hI s₀ s₁ hs₀ hs₁

end NHBandPoisson
