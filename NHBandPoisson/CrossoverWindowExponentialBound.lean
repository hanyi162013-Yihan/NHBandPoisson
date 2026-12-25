module

public import NHBandPoisson.CrossoverRankOnePinnedCountBound
public import NHBandPoisson.CrossoverRankOneReducedPalmCount
public import NHBandPoisson.SpectralDiskCount

/-! The finite-size counting estimate of Proposition 17.2, with the
two-source estimate given on the test circles. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Metric Set
open scoped BigOperators ENNReal NNReal

namespace NHBandPoisson

variable {l k m n : ℕ}
local notation "R" => Fin 1 ⊕ Fin m
local notation "I" => Site (1+k) (l+1)
local notation "M" => BandMatrix (1+k) (l+1)
local notation "U" => ComplexUnitary R
local notation "B" => BandEigenvalueIndex (1+k) (l+1)

private theorem eigenvalueCountIn_sub_one_le_complementDiskCount
    (A : M) (F : Matrix (Fin m) (Fin m) ℂ)
    {S : Set ℂ} {a ε : ℂ} (ha : a∈S) (hε : ε≠0)
    {r : ℝ} (hSep : ∀ z∈S, ‖ε⁻¹*(z-a)‖≤r)
    (hRoots : A.charpoly.roots={a}+F.charpoly.roots) :
    (eigenvalueCountIn A S:ℝ)-1≤crossoverClosedDiskCount r (ε⁻¹ • (F-a • 1)) := by
  let f : ℂ→ℝ := S.indicator 1
  have hFa : f a=1 := indicator_of_mem ha _
  have hCount : (eigenvalueCountIn A S:ℝ)-1=∑ j,f (orderedEigenvalues F j) := by
    rw [eigenvalueCountIn_cast_eq_sum]
    change (∑ j,f (orderedEigenvalues A j))-1=_
    rw [sum_orderedEigenvalues_eq_sum_roots A f,sum_orderedEigenvalues_eq_sum_roots F f,
      hRoots,Multiset.map_add,Multiset.map_singleton,Multiset.sum_add,Multiset.sum_singleton,hFa]
    ring
  rw [hCount]
  let g (z : ℂ) : ℝ := if ‖z‖≤r then 1 else 0
  change (∑ j,f (orderedEigenvalues F j))≤
    ∑ j,g (orderedEigenvalues (ε⁻¹ • (F-a • 1)) j)
  rw [sum_crossoverOrderedEigenvalues_shift_scale F a hε g]
  apply Finset.sum_le_sum
  intro j _
  let z := orderedEigenvalues F j
  change f z≤(if ‖ε⁻¹*(z-a)‖≤r then 1 else 0)
  by_cases hz : z∈S
  · rw [show f z=1 from indicator_of_mem hz _,ite_eq_left (hSep z hz)]
  · rw [show f z=0 from indicator_of_notMem hz _]
    split <;> norm_num

set_option maxHeartbeats 2300000 in
private theorem ae_crossoverRankOneRegressedWindowCount_le
    (d : (Fin 1 ⊕ Fin m)≃Site (1+k) (l+1))
    (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d))
    {S : Set ℂ} (hS : MeasurableSet S) {a ε : ℂ} (ha : a∈S) (hε : ε≠0)
    {r : ℝ} (hSep : ∀ z∈S, ‖ε⁻¹*(z-a)‖≤r) :
    ∀ᵐ p : ComplexUnitary (Fin 1 ⊕ Fin m) ×
        SchurFlagSplitRows (schurFlagReindexedRingSupport d) q ∂crossoverRankOneHaarPinMeasure d q a,
      (eigenvalueCountIn ((crossoverRankOneRegressedMatrix d q a p.1 p.2).submatrix d.symm d.symm) S:ℝ)-1≤
        crossoverClosedDiskCount r (ε⁻¹ • (crossoverRankOnePinnedComplement d q a p-a • 1)) := by
  let Q := schurFlagReindexedRingSupport d
  let X := ComplexUnitary (Fin 1 ⊕ Fin m) × SchurFlagSplitRows Q q
  let T (p : X) : Matrix R R ℂ := crossoverRankOneRegressedMatrix d q a p.1 p.2
  let A (p : X) : M := (T p).submatrix d.symm d.symm
  let F : X→Matrix (Fin m) (Fin m) ℂ := crossoverRankOnePinnedComplement d q a
  let K (p : X) : ℝ :=
    (eigenvalueCountIn (A p) S:ℝ)-1
  let G (p : X) : ℝ := crossoverClosedDiskCount r (ε⁻¹ • (F p-a • 1))
  have hT : Measurable T := measurable_crossoverRankOneRegressedMatrix_at_pin d q a
  have hA : Measurable A := by
    apply Measurable.of_eval_matrix
    intro i j
    change Measurable (fun p : X ↦ T p (d.symm i) (d.symm j))
    exact hT.eval_matrix
  have hK : Measurable K := ((measurable_eigenvalueCountIn_real hS).comp hA).sub measurable_const
  have hG : Measurable G := (measurable_crossoverClosedDiskCount r).comp
    (((continuous_id.sub continuous_const).const_smul ε⁻¹).measurable.comp
      (measurable_crossoverRankOnePinnedComplement d q a))
  change ∀ᵐ p ∂crossoverRankOneHaarPinMeasure d q a,K p≤G p
  refine ae_crossoverRankOneHaarPinMeasure_of_ae_fibres d q a (measurableSet_le hK hG) ?_
  filter_upwards [ae_haarFlag_rowPivots_ne_zero (schurFlagSupportedPivotEmbedding Q q)] with u hu
  filter_upwards [ae_crossoverRankOneRegressedMatrix_roots d q a u hu] with y hRoots
  exact eigenvalueCountIn_sub_one_le_complementDiskCount (A (u,y)) (F (u,y)) ha hε hSep hRoots

set_option maxHeartbeats 2800000 in
theorem lintegral_crossoverRankOneWindow_pinned_expCount_le_tilted
    (h : (l+1)*(1+k)=n+1) (hm : 1+m=n+1) {S : Set ℂ} (hS : MeasurableSet S)
    {ε : ℂ} (hε : ε≠0) {r s : ℝ} (hr : 0<r) (hs : 0≤s)
    (hSep : ∀ a∈S,∀ z∈S,‖ε⁻¹*(z-a)‖≤r) (C : ℝ≥0∞) (c : ℂ→ℂ) :
    let d := schurFlagRingLayout h hm
    let q := schurFlagRingPivots d (by omega : 1≤1+k)
    (∀ a∈S,∀ z∈sphere (0:ℂ) (r*Real.exp (s/2)),
      ENNReal.ofReal (‖Complex.exp (c a*z)‖^2)*crossoverRankOnePinTestIntensity d q a (a+ε*z)≤C) →
    (∫⁻ A : M, ENNReal.ofReal
      ((eigenvalueCountIn A S:ℝ)*Real.exp (s*((eigenvalueCountIn A S:ℝ)-1)))
      ∂matrixLaw (1+k) (l+1))≤C*volume S := by
  intro d q hCircle
  let Q := schurFlagReindexedRingSupport d
  let σ : ℝ≥0 := (6*(((1+k:ℕ):ℝ≥0)))⁻¹
  let cRef := ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+m) 1)
  let K (A : M) := (eigenvalueCountIn A S:ℝ)
  let E (A : M) := ENNReal.ofReal (Real.exp (s*(K A-1)))
  let g (p : ℂ×M) := S.indicator (fun _ ↦ E p.2) p.1
  have hK : Measurable K := measurable_eigenvalueCountIn_real hS
  have hE : Measurable E := ((hK.sub_const 1).const_mul s).exp.ennreal_ofReal
  have hg : Measurable g := by
    have hEq : g= (Prod.fst ⁻¹' S).indicator (E ∘ Prod.snd) := by
      ext p
      by_cases hp : p.1∈S <;> simp [g,hp]
    rw [hEq]
    exact (hE.comp measurable_snd).indicator (hS.preimage measurable_fst)
  have hStart (A : M) :
      ENNReal.ofReal (K A*Real.exp (s*(K A-1)))=∑ j : B,g (orderedEigenvalues A j,A) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    classical
    unfold g
    simp only [Set.indicator_apply,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    simp only [ENNReal.ofReal_natCast,eigenvalueCountIn,E]
  change (∫⁻ A : M,ENNReal.ofReal (K A*Real.exp (s*(K A-1)))
    ∂matrixLaw (1+k) (l+1))≤_
  simp_rw [hStart]
  rw [lintegral_crossoverRankOneMatrixPalmCoarea h hm g hg]
  let G (a : ℂ) (p : U×SchurFlagSplitRows Q q) :=
    ENNReal.ofReal (‖crossoverRankOnePinnedDet d q a a p‖^2)*
      g (a,(crossoverRankOneRegressedMatrix d q a p.1 p.2).submatrix d.symm d.symm)
  have hP (a : ℂ) : Measurable (G a) := by
    have hD := ((measurable_crossoverRankOnePinnedDet d q a a).norm.pow_const (2:ℕ)).ennreal_ofReal
    have hA := (continuous_id.matrix_submatrix d.symm d.symm).measurable.comp
      (measurable_crossoverRankOneRegressedMatrix_at_pin d q a)
    exact hD.mul (hg.comp (measurable_const.prodMk hA))
  calc
    _ = ∫⁻ a : ℂ, (∫⁻ p,G a p ∂crossoverRankOneHaarPinMeasure d q a) := by
      simp_rw [lintegral_crossoverRankOneHaarPinMeasure_eq d q _ (hP _)]
      exact (lintegral_const_mul' cRef _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ a : ℂ,S.indicator (fun _ ↦ C) a := by
      apply lintegral_mono
      intro a
      by_cases ha : a∈S
      · rw [indicator_of_mem ha]
        let K₀ (p : U×SchurFlagSplitRows Q q) :=
          K ((crossoverRankOneRegressedMatrix d q a p.1 p.2).submatrix d.symm d.symm)-1
        have hBound := lintegral_crossoverRankOneHaarPinMeasure_exp_count_le_tilted d q a ε (c a) hε hr hs K₀
          (ae_crossoverRankOneRegressedWindowCount_le d q hS ha hε (hSep a ha)) C (hCircle a ha)
        refine le_trans (le_of_eq ?_) hBound
        apply lintegral_congr
        intro p
        simp only [G,g,indicator_of_mem ha,E,K₀,ENNReal.ofReal_mul (sq_nonneg _)]
      · simp only [G,g,indicator_of_notMem ha,mul_zero,lintegral_zero,le_refl]
    _ = _ := lintegral_indicator_const hS _

set_option maxHeartbeats 2800000 in
theorem lintegral_crossoverRankOneWindow_pinned_expCount_le
    (h : (l+1)*(1+k)=n+1) (hm : 1+m=n+1) {S : Set ℂ} (hS : MeasurableSet S)
    {ε : ℂ} (hε : ε≠0) {r s : ℝ} (hr : 0<r) (hs : 0≤s)
    (hSep : ∀ a∈S,∀ z∈S,‖ε⁻¹*(z-a)‖≤r) (C : ℝ≥0∞) :
    let d := schurFlagRingLayout h hm
    let q := schurFlagRingPivots d (by omega : 1≤1+k)
    (∀ a∈S,∀ z∈sphere (0:ℂ) (r*Real.exp (s/2)),
      crossoverRankOnePinTestIntensity d q a (a+ε*z)≤C) →
    (∫⁻ A : M, ENNReal.ofReal
      ((eigenvalueCountIn A S:ℝ)*Real.exp (s*((eigenvalueCountIn A S:ℝ)-1)))
      ∂matrixLaw (1+k) (l+1))≤C*volume S := by
  intro d q hCircle
  apply lintegral_crossoverRankOneWindow_pinned_expCount_le_tilted h hm hS hε hr hs hSep C (fun _ ↦ 0)
  simpa only [zero_mul,Complex.exp_zero,norm_one,one_pow,ENNReal.ofReal_one,one_mul] using hCircle

/-- The two-source window estimate gives a bound on the exponential
moment of the unconditioned eigenvalue count. -/
theorem lintegral_crossoverRankOneWindow_expCount_le_tilted
    (h : (l+1)*(1+k)=n+1) (hm : 1+m=n+1) {S : Set ℂ} (hS : MeasurableSet S)
    {ε : ℂ} (hε : ε≠0) {r s : ℝ} (hr : 0<r) (hs : 0≤s)
    (hSep : ∀ a∈S,∀ z∈S,‖ε⁻¹*(z-a)‖≤r) (C : ℝ≥0∞) (c : ℂ→ℂ) :
    let d := schurFlagRingLayout h hm
    let q := schurFlagRingPivots d (by omega : 1≤1+k)
    (∀ a∈S,∀ z∈sphere (0:ℂ) (r*Real.exp (s/2)),
      ENNReal.ofReal (‖Complex.exp (c a*z)‖^2)*crossoverRankOnePinTestIntensity d q a (a+ε*z)≤C) →
    (∫⁻ A : M,ENNReal.ofReal (Real.exp (s*(eigenvalueCountIn A S:ℝ)))
        ∂matrixLaw (1+k) (l+1))≤1+ENNReal.ofReal (Real.exp s)*(C*volume S) := by
  intro d q hCircle
  let μ := matrixLaw (1+k) (l+1)
  let K (A : M) := (eigenvalueCountIn A S:ℝ)
  let F (A : M) := ENNReal.ofReal (K A*Real.exp (s*(K A-1)))
  have hK : Measurable K := measurable_eigenvalueCountIn_real hS
  have hF : Measurable F := (hK.mul ((hK.sub_const 1).const_mul s).exp).ennreal_ofReal
  have hCount := lintegral_crossoverRankOneWindow_pinned_expCount_le_tilted h hm hS hε hr hs hSep C c hCircle
  have hL (A : M) :
      ENNReal.ofReal (Real.exp (s*K A))≤1+ENNReal.ofReal (Real.exp s)*F A := by
    by_cases hA : eigenvalueCountIn A S=0
    · simp [K,F,hA]
    · have hA' : 1≤K A := by
        unfold K
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr hA
      have hExp : Real.exp (s*K A)=Real.exp s*Real.exp (s*(K A-1)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      refine le_trans ?_ (le_add_of_nonneg_left zero_le)
      unfold F
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),hExp]
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (Real.exp_nonneg _) hA') (Real.exp_nonneg _)
  calc
    _ ≤ ∫⁻ A : M,1+ENNReal.ofReal (Real.exp s)*F A ∂μ := lintegral_mono hL
    _ = 1+ENNReal.ofReal (Real.exp s)*(∫⁻ A : M,F A ∂μ) := by
      rw [lintegral_add_left measurable_const,lintegral_const_mul _ hF,lintegral_const]
      simp [μ]
    _ ≤ _ := add_le_add (le_refl 1) (mul_le_mul' le_rfl hCount)

/-- The two-source window estimate gives a bound on the exponential
moment of the unconditioned eigenvalue count. -/
theorem lintegral_crossoverRankOneWindow_expCount_le
    (h : (l+1)*(1+k)=n+1) (hm : 1+m=n+1) {S : Set ℂ} (hS : MeasurableSet S)
    {ε : ℂ} (hε : ε≠0) {r s : ℝ} (hr : 0<r) (hs : 0≤s)
    (hSep : ∀ a∈S,∀ z∈S,‖ε⁻¹*(z-a)‖≤r) (C : ℝ≥0∞) :
    let d := schurFlagRingLayout h hm
    let q := schurFlagRingPivots d (by omega : 1≤1+k)
    (∀ a∈S,∀ z∈sphere (0:ℂ) (r*Real.exp (s/2)),
      crossoverRankOnePinTestIntensity d q a (a+ε*z)≤C) →
    (∫⁻ A : M,ENNReal.ofReal (Real.exp (s*(eigenvalueCountIn A S:ℝ)))
        ∂matrixLaw (1+k) (l+1))≤1+ENNReal.ofReal (Real.exp s)*(C*volume S) := by
  intro d q hCircle
  apply lintegral_crossoverRankOneWindow_expCount_le_tilted h hm hS hε hr hs hSep C (fun _ ↦ 0)
  simpa only [zero_mul,Complex.exp_zero,norm_one,one_pow,ENNReal.ofReal_one,one_mul] using hCircle

end NHBandPoisson
