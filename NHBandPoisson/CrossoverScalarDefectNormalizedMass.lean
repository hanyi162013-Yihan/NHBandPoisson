module

public import NHBandPoisson.CrossoverScalarDefectLikelihoodMass

/-! Normalizing by the two pinned Gaussian volumes removes the
Gaussian scales from the scalar part of the absolute defect bound. -/

@[expose] public noncomputable section

open MeasureTheory Matrix Filter
open scoped BigOperators ENNReal Topology

namespace NHBandPoisson

theorem lintegral_crossoverPinnedGaussian_ne_zero_top {q δ W : ℝ}
    (hq : 0 ≤ q) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hBulk : q ≤ 1-δ) (hW : 0 < W) (n : ℕ) :
    let Z := ∫⁻ y : Fin n → ℝ, ginibreScalarTangentFreeWeight q W y
    Z ≠ 0 ∧ Z ≠ ⊤ := by
  intro Z
  let A := crossoverDefectPrecision (n := n+1) q 1 ∅
  let R := ENNReal.ofReal (Real.sqrt (3*Real.pi*((n+1:ℕ):ℝ)/(W*(1-q))))
  have hA : A.PosDef := posDef_crossoverDefectPrecision hq hδ hδ₁ hBulk
    (by norm_num) (by norm_num) ∅
  have hq' : q < 1 := hBulk.trans_lt (sub_lt_self _ hδ)
  have hR : R ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr
    (Real.sqrt_pos.mpr (div_pos (by positivity) (mul_pos hW (sub_pos.mpr hq'))))
  let V := (Real.sqrt A.det)⁻¹ * (Real.sqrt (2*Real.pi/(2*W)))^(n+1)
  have hV : 0 < V := mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hA.det_pos)) (by positivity)
  have hVol : (∫⁻ x : Fin (n+1) → ℝ, ENNReal.ofReal (Real.exp (-W*quadraticRingEnergy q x))) =
      ENNReal.ofReal V := by
    have h := lintegral_exp_neg_gaussianQuadratic hA (W := 2*W) (by positivity)
    rw [Fintype.card_fin] at h
    rw [← h]
    apply lintegral_congr
    intro x
    rw [← crossoverDefectPrecision_empty_form q 1 x]
    congr 2
    ring
  have hRel : R*Z=ENNReal.ofReal V :=
    (lintegral_crossoverGaussian_release_sum n hq' hW).symm.trans hVol
  constructor
  · intro hZ
    rw [hZ,mul_zero] at hRel
    exact ENNReal.ofReal_ne_zero_iff.mpr hV hRel.symm
  · intro hZ
    rw [hZ,ENNReal.mul_top hR] at hRel
    exact ENNReal.ofReal_ne_top hRel.symm

/-- The scalar envelope after the two pinned Gaussian volumes have
been canceled. The factor of the width from the omitted pair has
canceled the denominator of the two sum-release factors. -/
def crossoverScalarDefectMajorant (L : ℕ) (q W ε δ c a B C : ℝ) (k : ℕ) : ℝ :=
  let b := (min (δ/9) c)⁻¹
  let C₀ := max 1 (2*(Real.exp B*(Real.sqrt (Real.pi/a)+2/a))^2/Real.pi)
  Real.exp (2*C*((L:ℝ)/W+(L:ℝ)/Real.sqrt W)) * b^3 * (3*(L:ℝ)/(1-q)) *
    Real.exp (2*B) * ((b^3*C₀)*Real.exp (-a*min (ε^2) ε*W))^k

theorem exists_crossoverScalarTwoEnergyDefectLikelihood_finite_normalized_le {δ c a P B : ℝ}
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hc : 0 < c) (hc₁ : c ≤ 1) (ha : 0 < a)
    (hP : 0 < P) (hB : 0 ≤ B) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ {n : ℕ} (e : Equiv.Perm (Fin (n+1))), (∀ i,e.symm i ≠ i) →
        ∀ {q q' W ε : ℝ}, 0 ≤ q → q ≤ 1-δ → 0 ≤ q' → q' ≤ 1-δ → 1 ≤ W → B ≤ a*W →
          4*B ≤ Real.sqrt W → 2 ≤ min (δ/9) c * Real.sqrt W → 0 < ε → ε ≤ r →
        ∀ (D : Finset (Fin (n+1))) (i : Fin (n+1)),
        let E := insert i D
        ∀ (I : Finset (Fin (n+1))), (∀ j ∈ I, j ∉ E ∧ e.symm j ∉ E) →
        ∀ (s₀ s₁ : ℝ), |s₀| ≤ P*W → |s₁| ≤ P*W →
        let F₀ := ginibreAdjacentSumOn I e (crossoverPositiveScalarRemainder q ∘ ginibreEuclideanClip ε)
        let F₁ := ginibreAdjacentSumOn I e (crossoverCompactScalarRemainder q' ∘ ginibreEuclideanClip ε)
        let Z₀ := ∫⁻ y : Fin n → ℝ, ginibreScalarTangentFreeWeight q W y
        let Z₁ := ∫⁻ y : Fin n → ℝ, ginibreScalarTangentFreeWeight q' W y
        let X := crossoverRetainedScalarLikelihood q c W B s₀ E F₀ *
          crossoverRetainedScalarLikelihood q' c W B s₁ E F₁ *
          crossoverDroppedDefectCoordinateMass D i (a*W) B ε
        X ≠ ⊤ ∧ X.toReal/(Z₀.toReal*Z₁.toReal) ≤
          crossoverScalarDefectMajorant (n+1) (max q q') W ε δ c a B C D.card := by
  obtain ⟨r,C,hr,hC,H⟩ := exists_crossoverScalarTwoEnergyDefectLikelihood_product_le hδ hδ₁ hc hc₁ ha hP hB
  refine ⟨r,C,hr,hC,?_⟩
  intro n e he q q' W ε hq hBulk hq' hBulk' hW hBa hWidth₁ hWidth₂ hε hCut D i E I hI s₀ s₁ hs₀ hs₁ F₀ F₁ Z₀ Z₁ X
  have hW' := zero_lt_one.trans_le hW
  let Q := max q q'
  have hQ : 0<1-Q := sub_pos.mpr ((max_le hBulk hBulk').trans_lt (sub_lt_self _ hδ))
  obtain ⟨hZ₀,hZ₀'⟩ := lintegral_crossoverPinnedGaussian_ne_zero_top hq hδ hδ₁ hBulk hW' n
  obtain ⟨hZ₁,hZ₁'⟩ := lintegral_crossoverPinnedGaussian_ne_zero_top hq' hδ hδ₁ hBulk' hW' n
  have hZpos : 0<Z₀.toReal*Z₁.toReal := mul_pos (ENNReal.toReal_pos hZ₀ hZ₀')
    (ENNReal.toReal_pos hZ₁ hZ₁')
  let L : ℝ := (n+1:ℕ)
  let b := (min (δ/9) c)⁻¹
  let C₀ := max 1 (2*(Real.exp B*(Real.sqrt (Real.pi/a)+2/a))^2/Real.pi)
  let M := Real.exp (C*(L/W+L/Real.sqrt W))
  let K := Real.sqrt (b^(3*E.card))
  let R := Real.sqrt (3*Real.pi*L/(W*(1-Q)))
  let d := (W/Real.pi)*Real.exp (2*B)*(C₀*Real.exp (-a*min (ε^2) ε*W))^D.card
  let U (Z : ℝ≥0∞) := ENNReal.ofReal M*ENNReal.ofReal K*ENNReal.ofReal R*Z
  have hX : X ≤ (U Z₀*U Z₁)*ENNReal.ofReal d :=
    H e he hq hBulk hq' hBulk' hW hBa hWidth₁ hWidth₂ hε hCut D i I hI s₀ s₁ hs₀ hs₁
  have hU {Z : ℝ≥0∞} (hZ : Z ≠ ⊤) : U Z ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top) hZ
  have hd : 0 ≤ d := by unfold d C₀; positivity
  have hTop := ENNReal.mul_ne_top (ENNReal.mul_ne_top (hU hZ₀') (hU hZ₁')) (ENNReal.ofReal_ne_top (r := d))
  refine ⟨ne_top_of_le_ne_top hTop hX,?_⟩
  have hX' := ENNReal.toReal_mono hTop hX
  simp only [U,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (show 0 ≤ M from Real.exp_nonneg _),
    ENNReal.toReal_ofReal (show 0 ≤ K from Real.sqrt_nonneg _),
    ENNReal.toReal_ofReal (show 0 ≤ R from Real.sqrt_nonneg _),ENNReal.toReal_ofReal hd] at hX'
  apply (div_le_iff₀ hZpos).mpr
  refine hX'.trans ?_
  calc
    _ = M^2*K^2*R^2*(Z₀.toReal*Z₁.toReal)*d := by ring
    _ ≤ _ := by
      have hCard : E.card ≤ D.card+1 := Finset.card_insert_le _ _
      have hb : 1 ≤ b := by
        have hmin : 0 < min (δ/9) c := lt_min (by positivity) hc
        exact (one_le_inv₀ hmin).mpr (min_le_right _ _ |>.trans hc₁)
      have hK : K^2=b^(3*E.card) := Real.sq_sqrt (by unfold b; positivity)
      have hR : R^2=3*Real.pi*L/(W*(1-Q)) := Real.sq_sqrt (by unfold L; positivity)
      rw [hK,hR]
      have hKb : b^(3*E.card) ≤ b^(3*(D.card+1)) :=
        pow_le_pow_right₀ hb (Nat.mul_le_mul_left _ hCard)
      calc
        _ ≤ M^2*b^(3*(D.card+1))*(3*Real.pi*L/(W*(1-Q)))*(Z₀.toReal*Z₁.toReal)*d := by
          gcongr
        _ = crossoverScalarDefectMajorant (n+1) (max q q') W ε δ c a B C D.card * (Z₀.toReal*Z₁.toReal) := by
          let x := C₀*Real.exp (-a*min (ε^2) ε*W)
          have hR' : (3*Real.pi*L/(W*(1-Q)))*(W/Real.pi) = 3*L/(1-Q) := by
            field_simp
          have hM : M^2=Real.exp (2*C*(L/W+L/Real.sqrt W)) := by
            unfold M
            rw [← Real.exp_nat_mul]
            push_cast
            congr 1
            ring
          have hP' : b^(3*(D.card+1))*x^D.card = b^3*(b^3*x)^D.card := by
            rw [show 3*(D.card+1)=3+3*D.card by omega]
            simp only [pow_add,pow_mul,mul_pow]
            ring
          calc
            _ = M^2*((3*Real.pi*L/(W*(1-Q)))*(W/Real.pi))*Real.exp (2*B)*
                  (b^(3*(D.card+1))*x^D.card)*(Z₀.toReal*Z₁.toReal) := by unfold d x; ring
            _ = _ := by
              rw [hR',hM,hP']
              change _ = Real.exp (2*C*(L/W+L/Real.sqrt W))*b^3*(3*L/(1-Q))*
                Real.exp (2*B)*((b^3*C₀)*Real.exp (-a*min (ε^2) ε*W))^D.card*(Z₀.toReal*Z₁.toReal)
              unfold x
              rw [← mul_assoc (b^3)]
              ring

theorem exists_crossoverScalarDefectLikelihood_finite_normalized_le {δ c a P B : ℝ}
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
        let Z := ∫⁻ y : Fin n → ℝ, ginibreScalarTangentFreeWeight q W y
        let X := crossoverRetainedScalarLikelihood q c W B s₀ E F₀ *
          crossoverRetainedScalarLikelihood q c W B s₁ E F₁ *
          crossoverDroppedDefectCoordinateMass D i (a*W) B ε
        X ≠ ⊤ ∧ X.toReal/Z.toReal^2 ≤
          crossoverScalarDefectMajorant (n+1) q W ε δ c a B C D.card := by
  obtain ⟨r,C,hr,hC,H⟩ :=
    exists_crossoverScalarTwoEnergyDefectLikelihood_finite_normalized_le hδ hδ₁ hc hc₁ ha hP hB
  refine ⟨r,C,hr,hC,?_⟩
  intro n e he q W ε hq hBulk hW hBa hWidth₁ hWidth₂ hε hCut D i E I hI s₀ s₁ hs₀ hs₁
  simpa only [max_self,pow_two] using
    H e he hq hBulk hq hBulk hW hBa hWidth₁ hWidth₂ hε hCut D i I hI s₀ s₁ hs₀ hs₁

theorem exists_crossoverScalarDefectLikelihood_normalized_le {δ c a P B : ℝ}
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
        let Z := ∫⁻ y : Fin n → ℝ, ginibreScalarTangentFreeWeight q W y
        (crossoverRetainedScalarLikelihood q c W B s₀ E F₀ *
          crossoverRetainedScalarLikelihood q c W B s₁ E F₁ *
          crossoverDroppedDefectCoordinateMass D i (a*W) B ε).toReal/Z.toReal^2 ≤
          crossoverScalarDefectMajorant (n+1) q W ε δ c a B C D.card := by
  obtain ⟨r,C,hr,hC,H⟩ := exists_crossoverScalarDefectLikelihood_finite_normalized_le hδ hδ₁ hc hc₁ ha hP hB
  refine ⟨r,C,hr,hC,?_⟩
  intro n e he q W ε hq hBulk hW hBa hWidth₁ hWidth₂ hε hCut D i E I hI s₀ s₁ hs₀ hs₁
  exact (H e he hq hBulk hW hBa hWidth₁ hWidth₂ hε hCut D i I hI s₀ s₁ hs₀ hs₁).2

theorem tendsto_crossoverScalarDefectMajorant_sum (W Q : ℕ → ℝ) (L : ℕ → ℕ)
    (hW : Tendsto W atTop atTop) {A δ c a ε B C H : ℝ}
    (hA : 0 ≤ A) (hδ : 0 < δ) (hc : 0 < c) (ha : 0 < a) (hε : 0 < ε)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hAspect : ∀ᶠ n in atTop, (L n:ℝ) ≤ A*W n)
    (hBulk : ∀ᶠ n in atTop, Q n ≤ 1-δ) (p : ℕ) :
    Tendsto (fun n ↦ (W n)^p*Real.exp (H*Real.sqrt (W n)) *
      ∑ D ∈ (Finset.univ : Finset (Fin (L n))).powerset.erase ∅,
        crossoverScalarDefectMajorant (L n) (Q n) (W n) ε δ c a B C D.card)
      atTop (𝓝 0) := by
  let b := (min (δ/9) c)⁻¹
  let C₀ := max 1 (2*(Real.exp B*(Real.sqrt (Real.pi/a)+2/a))^2/Real.pi)
  let P := b^3*C₀
  let d := a*min (ε^2) ε
  let G := b^3*(3*A/δ)*Real.exp (2*B)
  have hb : 0 ≤ b := inv_nonneg.mpr (le_min (by positivity) hc.le)
  have hC₀ : 0 ≤ C₀ := (by norm_num : (0:ℝ)≤1).trans (le_max_left _ _)
  have hP : 0 ≤ P := mul_nonneg (pow_nonneg hb _) hC₀
  have hd : 0 < d := mul_pos ha (lt_min (by positivity) hε)
  have hRate (w : ℝ) : -d*w = -a*min (ε^2) ε*w := by unfold d; ring
  have hG : 0 ≤ G := mul_nonneg (mul_nonneg (pow_nonneg hb _) (by positivity)) (Real.exp_nonneg _)
  have hBig := (tendsto_crossoverDefectSetSum_weighted W L hW hA
    (show 0 ≤ H+4*C*A by positivity) hP hd hAspect (p+1) 1).const_mul G
  simp only [mul_zero,pow_one] at hBig
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hBig ?_ ?_
  · filter_upwards [hW.eventually_ge_atTop 1,hBulk] with n hWn hq
    have hW₀ : 0 ≤ W n := zero_le_one.trans hWn
    have hq₀ : 0 ≤ 1-Q n := hδ.le.trans (by linarith only [hq])
    apply mul_nonneg (by positivity)
    refine Finset.sum_nonneg fun D _ ↦ ?_
    simp only [crossoverScalarDefectMajorant,← hRate]
    change 0 ≤ Real.exp _ * b^3 * (3*(L n:ℝ)/(1-Q n))*Real.exp (2*B)*(P*Real.exp (-d*W n))^D.card
    positivity
  · filter_upwards [hW.eventually_ge_atTop 1,hAspect,hBulk] with n hWn hLn hq
    have hw : 0 < W n := zero_lt_one.trans_le hWn
    have hs : 0 < Real.sqrt (W n) := Real.sqrt_pos.mpr hw
    have hs₁ : 1 ≤ Real.sqrt (W n) := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hWn
    have hq₁ : δ ≤ 1-Q n := by linarith only [hq]
    have hq₀ := hδ.trans_le hq₁
    have hLW : (L n:ℝ)/W n ≤ A := (div_le_iff₀ hw).mpr hLn
    have hLS : (L n:ℝ)/Real.sqrt (W n) ≤ A*Real.sqrt (W n) := by
      apply (div_le_iff₀ hs).mpr
      simpa [mul_assoc,← pow_two,Real.sq_sqrt hw.le] using hLn
    have hExp : Real.exp (2*C*((L n:ℝ)/W n+(L n:ℝ)/Real.sqrt (W n))) ≤
        Real.exp (4*C*A*Real.sqrt (W n)) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_left (add_le_add hLW hLS)
        (show 0 ≤ 2*C by positivity),
        mul_le_mul_of_nonneg_left hs₁ (show 0 ≤ 2*C*A by positivity)]
    have hLδ : 3*(L n:ℝ)/(1-Q n) ≤ (3*A/δ)*W n := by
      calc
        _ ≤ 3*(L n:ℝ)/δ := div_le_div_of_nonneg_left (by positivity) hδ hq₁
        _ ≤ (3*(A*W n))/δ := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hLn (by norm_num)) hδ.le
        _ = _ := by ring
    have hPart (D : Finset (Fin (L n))) :
        crossoverScalarDefectMajorant (L n) (Q n) (W n) ε δ c a B C D.card ≤
          G*W n*Real.exp (4*C*A*Real.sqrt (W n))*
            ((P*W n)*Real.exp (-d*W n))^D.card := by
      have hPW : P ≤ P*W n := le_mul_of_one_le_right hP hWn
      simp only [crossoverScalarDefectMajorant,← hRate]
      change Real.exp _ * b^3 * (3*(L n:ℝ)/(1-Q n))*Real.exp (2*B)*(P*Real.exp (-d*W n))^D.card ≤ _
      calc
        _ ≤ Real.exp (4*C*A*Real.sqrt (W n))*b^3*((3*A/δ)*W n)*
            Real.exp (2*B)*((P*W n)*Real.exp (-d*W n))^D.card := by
          gcongr
        _ = _ := by unfold G; ring
    calc
      _ ≤ (W n)^p * Real.exp (H*Real.sqrt (W n)) *
          ∑ D ∈ (Finset.univ : Finset (Fin (L n))).powerset.erase ∅,
            G*W n*Real.exp (4*C*A*Real.sqrt (W n))*((P*W n)*Real.exp (-d*W n))^D.card :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun D _ ↦ hPart D) (by positivity)
      _ = _ := by
        rw [← Finset.mul_sum,crossoverDefectSetSum,pow_succ,add_mul,Real.exp_add]
        ring

end NHBandPoisson
