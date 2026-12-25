module

public import NHBandPoisson.GinibreOffChartNormalizedHaar
public import NHBandPoisson.GinibreRedistributedIntegrability

/-! The radial, angular and frame-action cutoffs have negligible mass
on every fixed microscopic source window in the Ginibre regime. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal NNReal ComplexOrder BigOperators Matrix.Norms.Elementwise

namespace NHBandPoisson

set_option maxHeartbeats 2500000 in
theorem exists_ginibreSchurOutsideSiteHaarMass_le_inverse_width
    {k : ℕ} (hk : 0<k) {δ₀ R θ t : ℝ} (hδ₀ : 0<δ₀) (hδ₁ : δ₀≤1)
    (hR : 0≤R) (hθ : 0≤θ) (ht : 0≤t) (hExclude : 0<θ ∨ 0<t)
    (b : ℕ) {εMax : ℝ} (hMax : 0<εMax)
    (bad : ℝ→ℝ→Set (Matrix (Fin k) (Fin k) ℂ))
    (hMeas : ∀ q ε,MeasurableSet (bad q ε))
    (hInclude : ∀ q ε,0<ε → (k:ℝ)*(4*ε)≤1-(q+δ₀/4) →
      ∀ S : Matrix (Fin k) (Fin k) ℂ,S.IsHermitian →
        S∈ginibreWishartRadialFailure (q+δ₀/4) → S∈bad q ε)
    (hMass : ∀ W : ℕ,0<W → ∀ q ε,0<ε → ε<1 → (k:ℝ)*(4*ε)≤1-(q+δ₀/4) →
      ginibreScaledWishartLaw (W:ℝ) W k (bad q ε) ≤
        ENNReal.ofReal (4*(k:ℝ)^2*Real.exp (-ginibreWishartTwoSidedRate ε*(W:ℝ)))) :
    ∃ ε η W₀ : ℝ, 0<ε ∧ ε≤εMax ∧ 0<η ∧ 1≤W₀ ∧
      ∀ {l n m : ℕ}, 3≤l+1 →
      W₀≤((k+n:ℕ):ℝ) → ((l+1:ℕ):ℝ)/((k+n:ℕ):ℝ)≤η →
      ∀ (d : (Fin k⊕Fin m)≃Site (k+n) (l+1))
        (p : SchurFlagSupportedPivots (k:=k) (schurFlagReindexedRingSupport d))
        (B₀ : ComplexUnitary (Fin k⊕Fin m)→Fin (l+1)→Matrix (Fin k) (Fin k) ℂ)
        (Q : ComplexUnitary (Fin k⊕Fin m)→Matrix (Fin (l+1)×Fin k) (Fin k) ℂ)
        (V : ComplexUnitary (Fin k⊕Fin m)→Matrix (Fin (l+1)×Fin k) (Fin (k*l)) ℂ),
      (∀ U, ∀ i,(schurFlagRingBlockMass d (schurFlagUnitaryColumns U) i).PosDef →
        (B₀ U i).PosDef ∧ B₀ U i*B₀ U i=schurFlagRingBlockMass d (schurFlagUnitaryColumns U) i ∧
          ∀ a b,Q U (i,a) b=B₀ U i a b) →
      (∀ U,(V U)ᴴ*V U=1) →
      ∀ (a : ℂ) (z : Fin k→ℂ) {e : ℝ}, ‖a‖≤1 → 0≤e → e^2≤1-δ₀ →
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
              (Q U) (V U) x.1 x.2 n) (μ.prod ν)) ∧
      ginibreSchurOutsideSiteHaarMass d p z Q V (e^2) θ t (bad (e^2) ε)*
        ENNReal.ofReal ((W*L)^b)≤ENNReal.ofReal W⁻¹ := by
  let D := (k:ℝ)
  let δ := δ₀/4
  let qMax := 1-δ₀
  let ε₁ := δ₀/(16*D)
  let ε := min ε₁ εMax
  have hD : 0<D := Nat.cast_pos.mpr hk
  have hD₁ : 1≤D := by unfold D; exact_mod_cast (show 1≤k from hk)
  have hδ : 0<δ := by unfold δ; positivity
  have hqMax : 0≤qMax := sub_nonneg.mpr hδ₁
  have hε : 0<ε := lt_min (by unfold ε₁; positivity) hMax
  have hε₁ : ε<1 := (min_le_left _ _).trans_lt (by
    unfold ε₁
    exact (div_lt_one (by positivity : 0<16*D)).mpr (by linarith only [hδ₁,hD₁]))
  let wRate := ginibreWishartTwoSidedRate ε
  let aRate := ginibreRingRadialAngularRate k δ qMax
  have hwRate : 0<wRate := ginibreWishartTwoSidedRate_pos hε hε₁
  have haRate : 0<aRate := by unfold aRate ginibreRingRadialAngularRate; positivity
  let c := min aRate (wRate/(32*D^2))
  have hc : 0<c := lt_min haRate (by positivity)
  let qRate := min (wRate/4) (c*θ/2)+(δ₀/2)*t
  have hRate : 0<qRate := by
    rcases hExclude with hθ' | ht'
    · exact add_pos_of_pos_of_nonneg (lt_min (by positivity) (by positivity)) (by positivity)
    · exact add_pos_of_nonneg_of_pos (le_min (by positivity) (by positivity)) (by positivity)
  obtain ⟨w₀,C,hw₀,_,H⟩ := exists_ginibreSchurOutsideSiteHaarMass_le k hδ₀ hc hε hε₁ hθ
  obtain ⟨η,w₁,hη,hw₁,H'⟩ := exists_ginibreOutsideChart_microscopic_radius_absorbed
    (C:=C) hRate hR k (k*k+b) hk
  let η' := min η (16*D^2)⁻¹
  let W₀ := max w₁ (max (w₀:ℝ) (max (2*D) (4*D/3+1)))
  refine ⟨ε,η',W₀,hε,min_le_right _ _,lt_min hη (by positivity),hw₁.trans (le_max_left _ _),?_⟩
  intro l n m hL hW₀ hRatio d p B₀ Q V hB hV a z e ha he hBulk hz W L ρ he' hz'
  have hw : 0<W := (zero_lt_one.trans_le hw₁).trans_le ((le_max_left _ _).trans hW₀)
  have hl : 1≤L := by unfold L; exact_mod_cast Nat.succ_pos l
  have hWidth₀ : (w₀:ℝ)≤W :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hW₀)
  have hWidth₂ : max (2*D) (4*D/3+1)≤W :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hW₀)
  have hKn : k≤n := by
    have h := (le_max_left _ _).trans hWidth₂
    change 2*(k:ℝ)≤((k+n:ℕ):ℝ) at h
    rw [Nat.cast_add] at h
    exact_mod_cast (show (k:ℝ)≤(n:ℝ) by linarith only [h])
  have hn : 0<n := hk.trans_le hKn
  have he₁ : e≤1 := by nlinarith only [hBulk,hδ₀,mul_nonneg he (show 0≤e+1 by positivity)]
  have hCone : (k:ℝ)*(4*ε)≤1-(e^2+δ) := by
    change D*(4*ε)≤_
    have hEq : D*(4*ε₁)=δ := by unfold ε₁ δ; field_simp; norm_num
    have hLe : D*(4*ε)≤δ :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
        hD.le).trans_eq hEq
    exact hLe.trans (by unfold δ; linarith only [hBulk,hδ₀])
  have hc' : c≤ginibreRingRadialAngularRate k δ qMax := min_le_left _ _
  have hPenalty : 2*(c*(n:ℝ)*(8*(k:ℝ)^2))≤wRate*W/2 := by
    have hlc : c≤wRate/(32*D^2) := min_le_right _ _
    have hlc' := (le_div_iff₀ (show 0<32*D^2 by positivity)).mp hlc
    have hnW : (n:ℝ)≤W := by unfold W; exact_mod_cast Nat.le_add_left n k
    change 2*(c*(n:ℝ)*(8*D^2))≤_
    nlinarith only [mul_le_mul_of_nonneg_right hlc' (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_left hnW hwRate.le]
  have hWidth : 4*(2*ginibreRingSpecialDimension k l)≤k+n := by
    have hRat : L/W≤(16*D^2)⁻¹ := hRatio.trans (min_le_right _ _)
    have h := (div_le_iff₀ hw).mp hRat
    have h₀ : L*(16*D^2)≤W := by
      have h' := mul_le_mul_of_nonneg_right h (show 0≤16*D^2 by positivity)
      rw [mul_comm ((16*D^2)⁻¹) W,mul_assoc,inv_mul_cancel₀ (by positivity : 16*D^2≠0),
        mul_one] at h'
      exact h'
    have h' : (l:ℝ)*(16*D^2)≤W := (mul_le_mul_of_nonneg_right
      (by unfold L; exact_mod_cast Nat.le_succ l) (by positivity)).trans h₀
    have hNat : ((4*(2*ginibreRingSpecialDimension k l):ℕ):ℝ)≤((k+n:ℕ):ℝ) := by
      unfold ginibreRingSpecialDimension
      push_cast
      convert h' using 1
      all_goals simp only [D,W,Nat.cast_add]
      all_goals ring
    exact_mod_cast hNat
  have hOuter := H hL hk hn hKn (Nat.cast_le.mp (show (w₀:ℝ)≤((k+n:ℕ):ℝ) from hWidth₀)) d p B₀ Q V hB hV z
    he he₁ hBulk hz hδ (show e^2≤qMax from hBulk) hc' (bad (e^2) ε) (hMeas _ _)
    (hInclude _ _ hε hCone) (hMass (k+n) (Nat.add_pos_left hk n) _ _ hε hε₁ hCone)
    hPenalty hWidth
    ((le_max_right _ _).trans hWidth₂) t
  have hAbs := H' (W:=W) (L:=L) ((le_max_left _ _).trans hW₀) hl
    (hRatio.trans (min_le_left _ _)) he a z ha he' hz'
  refine ⟨?_,?_⟩
  · filter_upwards [ae_schurFlagRingBlockMass_posDef d (Nat.add_pos_left hk n)
      (Nat.le_add_right k n)] with U hu
    intro v
    exact integrable_ginibreRingRedistributedIntegrand_pair hL hk hn d U (Q U) (V U) (B₀ U)
      (hV U) (fun i ↦ hB U i (hu i)) z (schurFlagUpperOfSpectral z v)
      he he₁ hz hδ (show e^2≤qMax from hBulk) hc hc' hε hε₁ hCone hPenalty hWidth
  · dsimp only at hOuter
    refine (mul_le_mul' hOuter le_rfl).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    simpa only [pow_add,mul_assoc,mul_right_comm,mul_comm,qRate,wRate,W,L] using hAbs

theorem exists_ginibreSchurOutsideHaarMass_le_inverse_width
    {k : ℕ} (hk : 0<k) {δ₀ R θ t : ℝ} (hδ₀ : 0<δ₀) (hδ₁ : δ₀≤1)
    (hR : 0≤R) (hθ : 0≤θ) (ht : 0≤t) (hExclude : 0<θ ∨ 0<t) :
    ∃ η W₀ : ℝ, 0<η ∧ 1≤W₀ ∧
      ∀ {l n m : ℕ}, 3≤l+1 →
      W₀≤((k+n:ℕ):ℝ) → ((l+1:ℕ):ℝ)/((k+n:ℕ):ℝ)≤η →
      ∀ (d : (Fin k⊕Fin m)≃Site (k+n) (l+1))
        (p : SchurFlagSupportedPivots (k:=k) (schurFlagReindexedRingSupport d))
        (B₀ : ComplexUnitary (Fin k⊕Fin m)→Fin (l+1)→Matrix (Fin k) (Fin k) ℂ)
        (Q : ComplexUnitary (Fin k⊕Fin m)→Matrix (Fin (l+1)×Fin k) (Fin k) ℂ)
        (V : ComplexUnitary (Fin k⊕Fin m)→Matrix (Fin (l+1)×Fin k) (Fin (k*l)) ℂ),
      (∀ U, ∀ i,(schurFlagRingBlockMass d (schurFlagUnitaryColumns U) i).PosDef →
        (B₀ U i).PosDef ∧ B₀ U i*B₀ U i=schurFlagRingBlockMass d (schurFlagUnitaryColumns U) i ∧
          ∀ a b,Q U (i,a) b=B₀ U i a b) →
      (∀ U,(V U)ᴴ*V U=1) →
      ∀ (a : ℂ) (z : Fin k→ℂ) {e : ℝ}, ‖a‖≤1 → 0≤e → e^2≤1-δ₀ →
      (∀ i,‖z i‖≤e) →
      let W := ((k+n:ℕ):ℝ)
      let L := ((l+1:ℕ):ℝ)
      let ρ := R/Real.sqrt (W*L)
      e≤‖a‖+ρ → (∀ i,‖z i-a‖≤ρ) →
      ginibreSchurOutsideHaarMass d p z Q V (e^2) (δ₀/4) θ t≤ENNReal.ofReal W⁻¹ := by
  obtain ⟨ε,η,W₀,_,_,hη,hW₀,H⟩ := exists_ginibreSchurOutsideSiteHaarMass_le_inverse_width
    hk hδ₀ hδ₁ hR hθ ht hExclude 0 (show (0:ℝ)<1 from zero_lt_one)
    (fun q _ ↦ ginibreWishartRadialFailure (q+δ₀/4))
    (fun _ _ ↦ measurableSet_ginibreWishartRadialFailure _)
    (fun _ _ _ _ _ _ hx ↦ hx)
    (fun W hW _ _ hε hε₁ hCone ↦ measure_ginibreWishartRadialFailure_le W hW hε hε₁ hCone)
  refine ⟨η,W₀,hη,hW₀,?_⟩
  intro l n m hL hW hRatio d p B₀ Q V hB hV a z e ha he hBulk hz W L ρ he' hz'
  simpa only [pow_zero,ENNReal.ofReal_one,mul_one,ginibreSchurOutsideHaarMass,W] using
    (H hL hW hRatio d p B₀ Q V hB hV a z ha he hBulk hz he' hz').2

end NHBandPoisson
