module

public import NHBandPoisson.GinibreCanonicalSchurFrame
public import NHBandPoisson.GinibreMicroscopicOffChartMass
public import NHBandPoisson.GinibreSchurNormTest

/-! The absolute excluded-chart estimate in the measurable coordinates
of the conditional ring Schur formula. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal NNReal ComplexOrder Matrix.Norms.Elementwise BigOperators

namespace NHBandPoisson

variable {k l n m : ℕ}

def ginibreSchurCanonicalOutsideHaarMass
    (d : (Fin k⊕Fin m)≃Site (k+n) (l+1))
    (p : SchurFlagSupportedPivots (k:=k) (schurFlagReindexedRingSupport d))
    (z : Fin k→ℂ) (q δ θ t : ℝ) : ℝ≥0∞ :=
  ginibreSchurOutsideHaarMass d p z (ginibreRingCanonicalAmplitude d)
    (ginibreRingCanonicalComplement d) q δ θ t

theorem exists_ginibreSchurCanonicalOutsideHaarMass_le_inverse_width
    {k : ℕ} (hk : 0<k) {δ₀ R θ t : ℝ} (hδ₀ : 0<δ₀) (hδ₁ : δ₀≤1)
    (hR : 0≤R) (hθ : 0≤θ) (ht : 0≤t) (hExclude : 0<θ ∨ 0<t) :
    ∃ η W₀ : ℝ, 0<η ∧ 1≤W₀ ∧
      ∀ {l n m : ℕ}, 3≤l+1 →
      W₀≤((k+n:ℕ):ℝ) → ((l+1:ℕ):ℝ)/((k+n:ℕ):ℝ)≤η →
      ∀ (d : (Fin k⊕Fin m)≃Site (k+n) (l+1))
        (p : SchurFlagSupportedPivots (k:=k) (schurFlagReindexedRingSupport d))
        (a : ℂ) (z : Fin k→ℂ) {e : ℝ}, ‖a‖≤1 → 0≤e → e^2≤1-δ₀ →
      (∀ i,‖z i‖≤e) →
      let W := ((k+n:ℕ):ℝ)
      let L := ((l+1:ℕ):ℝ)
      let ρ := R/Real.sqrt (W*L)
      e≤‖a‖+ρ → (∀ i,‖z i-a‖≤ρ) →
      ginibreSchurCanonicalOutsideHaarMass d p z (e^2) (δ₀/4) θ t≤ENNReal.ofReal W⁻¹ := by
  obtain ⟨η,W₀,hη,hW₀,H⟩ := exists_ginibreSchurOutsideHaarMass_le_inverse_width
    hk hδ₀ hδ₁ hR hθ ht hExclude
  refine ⟨η,W₀,hη,hW₀,?_⟩
  intro l n m hL hW hRatio d p a z e ha he hBulk hz
  refine H hL hW hRatio d p
    (ginibreRingFrameBlockRoot d) (ginibreRingCanonicalAmplitude d) (ginibreRingCanonicalComplement d)
    ?_ (ginibreRingCanonicalComplement_isometry d) a z ha he hBulk hz
  intro u i hu
  obtain ⟨hPos,hSq⟩ := ginibreRingFrameBlockRoot_properties d u i hu
  exact ⟨hPos,hSq,fun _ _ ↦ rfl⟩

theorem ginibreSchurOutsideSiteHaarMass_mono
    (d : (Fin k⊕Fin m)≃Site (k+n) (l+1))
    (p : SchurFlagSupportedPivots (k:=k) (schurFlagReindexedRingSupport d))
    (z : Fin k→ℂ)
    (Q : ComplexUnitary (Fin k⊕Fin m)→Matrix (Fin (l+1)×Fin k) (Fin k) ℂ)
    (V : ComplexUnitary (Fin k⊕Fin m)→Matrix (Fin (l+1)×Fin k) (Fin (k*l)) ℂ)
    (q θ t : ℝ) {B B' : Set (Matrix (Fin k) (Fin k) ℂ)} (hB : B⊆B') :
    ginibreSchurOutsideSiteHaarMass d p z Q V q θ t B≤ginibreSchurOutsideSiteHaarMass d p z Q V q θ t B' := by
  unfold ginibreSchurOutsideSiteHaarMass
  apply mul_le_mul' le_rfl
  apply lintegral_mono
  intro u
  dsimp only
  split_ifs
  · apply lintegral_mono
    intro v
    apply mul_le_mul' le_rfl
    unfold ginibreRingRedistributedOutsideSiteIntegral
    apply lintegral_mono
    intro Y
    apply lintegral_mono
    intro X
    let bad (C : Set (Matrix (Fin k) (Fin k) ℂ)) :
        Set (Fin (l+1)→Matrix (Fin k) (Fin k) ℂ) :=
      {Z | (∃ i : Fin (l+1),ginibreShiftedRadialField q Z i∈C) ∨ Y∈ginibreAngularFieldFailure θ}
    change (bad B).indicator _ X≤(bad B').indicator _ X
    by_cases h : X∈bad B
    · have h' : X∈bad B' := by
        rcases h with ⟨i,hi⟩ | hy
        · exact Or.inl ⟨i,hB hi⟩
        · exact Or.inr hy
      rw [indicator_of_mem h,indicator_of_mem h']
    · rw [indicator_of_notMem h]
      exact bot_le
  · exact le_rfl

open scoped Matrix.Norms.L2Operator in
/-- Operator norm at a single radial site, used in the retained reference tube. -/
def ginibreWishartOperatorTubeFailure (k : ℕ) (r : ℝ) : Set (Matrix (Fin k) (Fin k) ℂ) :=
  {S | r≤‖S-1‖}

open scoped Matrix.Norms.L2Operator in
theorem measurableSet_ginibreWishartOperatorTubeFailure (k : ℕ) (r : ℝ) :
    MeasurableSet (ginibreWishartOperatorTubeFailure k r) := by
  let A := Matrix (Fin k) (Fin k) ℂ
  have hm : Measurable (fun S : A ↦ S-(1:A)) := measurable_id.sub_const _
  exact measurableSet_le measurable_const hm.norm

private theorem ginibreWishartOperatorTubeFailure_subset {r ε : ℝ}
    (hk : 0<k) (hε : ε≤r/(4*(k:ℝ))) :
    ginibreWishartOperatorTubeFailure k r⊆ginibreWishartTubeFailure k ε := by
  intro S hS
  let A := S-1
  let s := (k:ℝ)*‖A‖
  have hs : 0≤s := by unfold s; positivity
  have hi (i : Fin k) : (∑ j,‖A i j‖)≤s := by
    calc
      _ ≤ ∑ _ : Fin k,‖A‖ := Finset.sum_le_sum fun _ _ ↦ Matrix.norm_entry_le_entrywise_sup_norm A
      _ = _ := by simp [s,nsmul_eq_mul]
  have hj (j : Fin k) : (∑ i,‖A i j‖)≤s := by
    calc
      _ ≤ ∑ _ : Fin k,‖A‖ := Finset.sum_le_sum fun _ _ ↦ Matrix.norm_entry_le_entrywise_sup_norm A
      _ = _ := by simp [s,nsmul_eq_mul]
  have hOp := l2_norm_le_ginibreComplexSchurTest A hs hs hi hj
  rw [← sq,Real.sqrt_sq hs] at hOp
  have hLe : r≤s := le_trans hS hOp
  have hk' : (0:ℝ)<k := Nat.cast_pos.mpr hk
  have hε' := (le_div_iff₀ (by positivity : 0<4*(k:ℝ))).mp hε
  have hDb : 4*ε*(k:ℝ)≤r := by nlinarith only [hε']
  apply (mul_le_mul_iff_of_pos_right hk').mp
  simpa only [ginibreWishartTubeFailure,Set.mem_ofPred_eq,s,mul_comm (k:ℝ) ‖A‖] using hDb.trans hLe

theorem exists_ginibreSchurCanonicalOutsideTube_integrable_and_le_inverse_width
    {k : ℕ} (hk : 0<k) {δ₀ R r θ t : ℝ} (hδ₀ : 0<δ₀) (hδ₁ : δ₀≤1)
    (hR : 0≤R) (hr : 0<r) (hθ : 0≤θ) (ht : 0≤t) (hExclude : 0<θ ∨ 0<t) (b : ℕ) :
    ∃ η W₀ : ℝ, 0<η ∧ 1≤W₀ ∧
      ∀ {l n m : ℕ}, 3≤l+1 →
      W₀≤((k+n:ℕ):ℝ) → ((l+1:ℕ):ℝ)/((k+n:ℕ):ℝ)≤η →
      ∀ (d : (Fin k⊕Fin m)≃Site (k+n) (l+1))
        (p : SchurFlagSupportedPivots (k:=k) (schurFlagReindexedRingSupport d))
        (a : ℂ) (z : Fin k→ℂ) {e : ℝ}, ‖a‖≤1 → 0≤e → e^2≤1-δ₀ →
      (∀ i,‖z i‖≤e) →
      let W := ((k+n:ℕ):ℝ)
      let L := ((l+1:ℕ):ℝ)
      let ρ := R/Real.sqrt (W*L)
      e≤‖a‖+ρ → (∀ i,‖z i-a‖≤ρ) →
      let μ := Measure.pi (fun _ : Fin (l+1) ↦ ginibreScaledWishartLaw W k k)
      let ν := Measure.pi (fun _ : Fin (l+1) ↦ complexUnitaryHaar (Fin k))
      (∀ᵐ U : ComplexUnitary (Fin k⊕Fin m) ∂complexUnitaryHaar (Fin k⊕Fin m),
        ∀ v : FlagLowerEntry k→ℂ,
          Integrable (fun x : (Fin (l+1)→Matrix (Fin k) (Fin k) ℂ)×
            (Fin (l+1)→ComplexUnitary (Fin k)) ↦
            ginibreRingRedistributedIntegrand z (schurFlagUpperOfSpectral z v)
              (ginibreRingCanonicalAmplitude d U) (ginibreRingCanonicalComplement d U)
              x.1 x.2 n) (μ.prod ν)) ∧
      ginibreSchurOutsideSiteHaarMass d p z (ginibreRingCanonicalAmplitude d)
        (ginibreRingCanonicalComplement d) (e^2) θ t (ginibreWishartOperatorTubeFailure k r)*
        ENNReal.ofReal ((W*L)^b)≤ENNReal.ofReal W⁻¹ := by
  have hk' : (0:ℝ)<k := Nat.cast_pos.mpr hk
  have hMax : 0<r/(4*(k:ℝ)) := by positivity
  obtain ⟨ε,η,W₀,_,hε,hη,hW₀,H⟩ := exists_ginibreSchurOutsideSiteHaarMass_le_inverse_width
    hk hδ₀ hδ₁ hR hθ ht hExclude b hMax (fun _ ε ↦ ginibreWishartTubeFailure k ε)
    (fun _ ε ↦ measurableSet_ginibreWishartTubeFailure k ε)
    (fun _ _ hε hWidth _ hS hFail ↦
      ginibreWishartRadialFailure_subset_tubeFailure_of_isHermitian hε hWidth hS hFail)
    (fun W hW _ _ hε hε' _ ↦ measure_ginibreWishart_matrix_far_le W hW hε hε')
  refine ⟨η,W₀,hη,hW₀,?_⟩
  intro l n m hL hW hRatio d p a z e ha he hBulk hz W L ρ he' hz'
  have hBd := H hL hW hRatio d p (ginibreRingFrameBlockRoot d) (ginibreRingCanonicalAmplitude d)
    (ginibreRingCanonicalComplement d) (fun u i hP ↦
      ⟨(ginibreRingFrameBlockRoot_properties d u i hP).1,(ginibreRingFrameBlockRoot_properties d u i hP).2,
        fun _ _ ↦ rfl⟩) (ginibreRingCanonicalComplement_isometry d)
    a z ha he hBulk hz he' hz'
  have hMono := ginibreSchurOutsideSiteHaarMass_mono d p z
    (ginibreRingCanonicalAmplitude d) (ginibreRingCanonicalComplement d) (e^2) θ t
    (ginibreWishartOperatorTubeFailure_subset hk hε)
  exact ⟨hBd.1,(mul_le_mul' hMono le_rfl).trans hBd.2⟩

theorem exists_ginibreSchurCanonicalOutsideTubeMass_le_inverse_width
    {k : ℕ} (hk : 0<k) {δ₀ R r θ t : ℝ} (hδ₀ : 0<δ₀) (hδ₁ : δ₀≤1)
    (hR : 0≤R) (hr : 0<r) (hθ : 0≤θ) (ht : 0≤t) (hExclude : 0<θ ∨ 0<t) :
    ∃ η W₀ : ℝ, 0<η ∧ 1≤W₀ ∧
      ∀ {l n m : ℕ}, 3≤l+1 →
      W₀≤((k+n:ℕ):ℝ) → ((l+1:ℕ):ℝ)/((k+n:ℕ):ℝ)≤η →
      ∀ (d : (Fin k⊕Fin m)≃Site (k+n) (l+1))
        (p : SchurFlagSupportedPivots (k:=k) (schurFlagReindexedRingSupport d))
        (a : ℂ) (z : Fin k→ℂ) {e : ℝ}, ‖a‖≤1 → 0≤e → e^2≤1-δ₀ →
      (∀ i,‖z i‖≤e) →
      let W := ((k+n:ℕ):ℝ)
      let L := ((l+1:ℕ):ℝ)
      let ρ := R/Real.sqrt (W*L)
      e≤‖a‖+ρ → (∀ i,‖z i-a‖≤ρ) →
      ginibreSchurOutsideSiteHaarMass d p z (ginibreRingCanonicalAmplitude d)
        (ginibreRingCanonicalComplement d) (e^2) θ t (ginibreWishartOperatorTubeFailure k r)≤
        ENNReal.ofReal W⁻¹ := by
  obtain ⟨η,W₀,hη,hW₀,H⟩ := exists_ginibreSchurCanonicalOutsideTube_integrable_and_le_inverse_width
    hk hδ₀ hδ₁ hR hr hθ ht hExclude 0
  refine ⟨η,W₀,hη,hW₀,?_⟩
  intro l n m hL hW hRatio d p a z e ha he hBulk hz W L ρ he' hz'
  simpa only [pow_zero,ENNReal.ofReal_one,mul_one] using
    (H hL hW hRatio d p a z ha he hBulk hz he' hz').2

end NHBandPoisson
