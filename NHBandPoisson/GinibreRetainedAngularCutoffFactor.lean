module

public import NHBandPoisson.GinibrePhysicalAngularCutoff
public import NHBandPoisson.GinibreRetainedSchurPointwiseAssembly
public import NHBandPoisson.GinibreMicroscopicExponentialError

/-! On closed increments the angular chart density is the physical
ordinary weight times a measurable cutoff in the interval from zero
to one. The cutoff is one in a fixed small physical neighborhood. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped Matrix.Norms.Operator BigOperators

namespace NHBandPoisson

variable {k l : ℕ}
local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "J[" l "]" => Fin (l+1)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "U[" k "," l "]" => (J[l]→G[k])

theorem measurable_ginibreRingOrdinaryAngularFactor (W : ℝ) (n : ℕ) (q : ℝ) :
    Measurable (ginibreRingOrdinaryAngularFactor (k:=k) (l:=l) W n q) := by
  unfold ginibreRingOrdinaryAngularFactor
  apply Finset.measurable_prod
  intro i _
  have hG : Continuous (fun Y : U[k,l] ↦ ginibreRingRadialAngularFactor Y i) :=
    (continuous_ginibreRingAngularLower i).matrix_mul
      (continuous_subtype_val.comp (continuous_apply i))
  apply (hG.matrix_det.measurable.pow_const _).mul
  apply Complex.measurable_exp.comp
  have hInv := ginibreMeasurable_matrix_inv_of_continuous (k:=k) hG
  have hT : Continuous (Matrix.trace : M[k]→ℂ) := continuous_id.matrix_trace
  exact (hT.measurable.comp (hInv.sub_const (1:M[k]))).const_mul _

set_option maxHeartbeats 6000000 in
theorem exists_ginibreRetainedAngularCutoff_factor (k : ℕ) (hk : 0<k)
    {qMax : ℝ} (hq₀ : 0≤qMax) (hq₁ : qMax<1) :
    ∃ R₀>0,∀ {R ε : ℝ},0<R → R≤R₀ → 0<ε → ∃ θ>0,
      ∀ (l n : ℕ),3≤l+1 → ∀ q∈Icc 0 qMax,
      let W := k+n
      let p := (finRotate (l+1)).symm
      let β := ginibreAngularIncrementWeight q
      let E := @ginibreProductExponential k J[l] _
      let A := ginibreCyclicCoordinateTransfer (k:=k) p β (1-β)
      let S := ginibreCyclicTransferDomain (k:=k) (J:=J[l]) R
      ∀ F : U[k,l]→ℂ, Continuous F → F.support⊆E '' S →
      (∀ x∈S,F (E x)=(ginibreAngularHeatCutoff ε (E (A x)):ℂ)*
        Complex.exp (ginibreCyclicOrdinaryAngularAction p W q (ginibreCyclicCoordinateMatrix x))) →
      ∃ c : G[k]×U[k,l]→ℝ,Measurable c ∧ (∀ y,c y∈Icc (0:ℝ) 1) ∧
        ∀ (U₀ : G[k]) (y : U[k,l]),ginibreOrderedFinProduct y=1 →
          F y=(c (U₀,y):ℂ)*ginibreRingOrdinaryAngularFactor W n q (ginibreClosedHeightReadout U₀ y) ∧
          ((∀ i,ginibreAngularStepEnergy (y i)<θ) → c (U₀,y)=1) ∧
          (c (U₀,y)≠0 → y∈E '' S) := by
  obtain ⟨R₀,hR₀,HOrd⟩ := exists_exp_ginibreCyclicOrdinaryAngularAction_eq k
  refine ⟨R₀,hR₀,?_⟩
  intro R ε hR hR' hε
  obtain ⟨θ,hθ,Hcut⟩ := exists_ginibrePhysicalAngularCutoff_eq_one k hk hq₀ hq₁ hR hε
  refine ⟨θ,hθ,?_⟩
  intro l n hl q hq W p β E A S F hF hS hOn
  let B (y : G[k]×U[k,l]) := ginibreRingOrdinaryAngularFactor W n q (ginibreClosedHeightReadout y.1 y.2)
  let c (y : G[k]×U[k,l]) := max 0 (min 1 ((F y.2)/(B y)).re)
  have hB : Measurable B := (measurable_ginibreRingOrdinaryAngularFactor W n q).comp
    (measurable_ginibreClosedHeightReadout l)
  have hc : Measurable c := measurable_const.max (measurable_const.min
    (Complex.measurable_re.comp ((hF.measurable.comp measurable_snd).div hB)))
  refine ⟨c,hc,fun y ↦ ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩,?_⟩
  intro U₀ y hClose
  have hChart (x : _) (hx : x∈S) (hE : E x=y) :
      B (U₀,y)=Complex.exp (ginibreCyclicOrdinaryAngularAction p W q (ginibreCyclicCoordinateMatrix x)) ∧
      c (U₀,y)=ginibreAngularHeatCutoff ε (E (A x)) := by
    let ξ := ginibreCyclicCoordinateMatrix (k:=k) x
    have hξ (i : J[l]) : (ξ i).IsHermitian := by
      unfold ξ ginibreCyclicCoordinateMatrix
      rw [ginibreHermitianCoordinateMap_apply]
      exact isHermitian_ginibreHermitianRealCoordinates _
    let Y := ginibreClosedHeightReadout U₀ y
    have hRot (i : J[l]) : Y (finRotate (l+1) i)=Y i*ginibreHermitianExponential (ξ i) (hξ i) := by
      have he : y i=ginibreHermitianExponential (ξ i) (hξ i) := by rw [← hE]; rfl
      have h := ginibreClosedHeightReadout_rotate U₀ y hClose i
      rwa [he] at h
    have hSite (i : J[l]) : ginibreRingRadialAngularFactor Y i=
        ginibreOrdinaryAngularSiteMatrix (ξ (p i)) (ξ i) :=
      ginibreRingRadialAngularFactor_eq_exponentialDeviation hl Y ξ hξ hRot i
    have hOrd := HOrd p W (show k≤W by unfold W; omega) q ξ (fun i ↦ (hx i).trans hR')
    rw [show W-k=n by unfold W; omega] at hOrd
    have hBE : B (U₀,y)=Complex.exp (ginibreCyclicOrdinaryAngularAction p W q ξ) := by
      change ginibreRingOrdinaryAngularFactor (W:ℝ) n q Y=_
      unfold ginibreRingOrdinaryAngularFactor
      simp only [hSite]
      exact hOrd.symm
    have hBN : B (U₀,y)≠0 := fun he ↦ Complex.exp_ne_zero _ (hBE.symm.trans he)
    have hFval := hOn x hx
    rw [hE,← hBE] at hFval
    let f := ginibreAngularHeatCutoff ε (E (A x))
    have hf := ginibreAngularHeatCutoff_mem_Icc ε (E (A x))
    refine ⟨hBE,?_⟩
    change max 0 (min 1 (F y/B (U₀,y)).re)=f
    rw [hFval,mul_div_cancel_right₀ _ hBN,Complex.ofReal_re,min_eq_right hf.2,max_eq_right hf.1]
  constructor
  · change F y=(c (U₀,y):ℂ)*B (U₀,y)
    by_cases hy : y∈E '' S
    · obtain ⟨x,hx,he⟩ := hy
      have h := hChart x hx he
      rw [h.1,h.2,← he]
      exact hOn x hx
    · have h0 := Function.support_subset_iff'.mp hS _ hy
      have he : c (U₀,y)=0 := by unfold c; simp [h0]
      rw [h0,he,Complex.ofReal_zero,zero_mul]
  · constructor
    · intro hy
      obtain ⟨x,hx,he,h1⟩ := Hcut l q hq y hy
      exact (hChart x hx he).2.trans h1
    · intro hc₀
      by_contra hy
      have h0 := Function.support_subset_iff'.mp hS _ hy
      exact hc₀ (by unfold c; simp [h0])

end NHBandPoisson
