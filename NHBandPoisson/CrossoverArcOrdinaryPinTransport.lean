module

public import NHBandPoisson.CrossoverArcOrdinaryPinShift

/-! The interpolating pin and the ordinary pin have the same solved
matrix after the diagonal translation. Their marked intensities differ
by the Gaussian likelihood and the ratio of the spectral Jacobians. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Polynomial
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {W l : ℕ}
local notation "I" => Site W l
local notation "M" => BandMatrix W l

def crossoverArcRestrictionOrdinaryMark
    (U V : Finset I) (H η : I→ℂ) (ε s σ : ℂ) (g : M × ℂ→ℝ≥0∞) (x : M × ℂ) : ℝ≥0∞ :=
  let δ := crossoverArcOrdinaryPinOffset U V H η ε s σ x.2
  let A := x.1-Matrix.diagonal δ
  let p := crossoverArcRestrictionPencilPolynomial U V A H η ε s σ
  let q := crossoverArcOrdinaryPencil ε x.1
  crossoverArcOrdinaryPinLikelihood δ x.1*(ENNReal.ofReal (‖p.derivative.eval x.2/q.derivative.eval x.2‖^2)*g (A,x.2))

theorem measurable_crossoverArcRestrictionOrdinaryMark
    (U V : Finset I) (hVU : V⊆U) (H η : I→ℂ) (ε s σ : ℂ) {g : M × ℂ→ℝ≥0∞}
    (hg : Measurable g) : Measurable (crossoverArcRestrictionOrdinaryMark U V H η ε s σ g) := by
  let δ := crossoverArcOrdinaryPinOffset U V H η ε s σ
  have hδ : Continuous δ := continuous_crossoverArcOrdinaryPinOffset U V H η ε s σ
  let pre (x : M × ℂ) := (x.1-Matrix.diagonal (δ x.2),x.2)
  have hPre : Continuous pre :=
    (continuous_fst.sub (hδ.matrix_diagonal.comp continuous_snd)).prodMk continuous_snd
  have hp := (continuous_crossoverArcRestriction_fixedParameters_rootData U V hVU H η ε s σ).2.1
  have hq := (continuous_crossoverArcRestriction_fixedParameters_rootData Finset.univ Finset.univ
    (Finset.Subset.refl _) (fun _ : I ↦ 0) (fun _ : I ↦ 0) ε 0 0).2.1
  have hL := measurable_crossoverArcOrdinaryPinLikelihood (fun x : M × ℂ ↦ δ x.2) Prod.fst
    (fun i ↦ ((continuous_apply i).comp (hδ.comp continuous_snd)).measurable) measurable_fst
  exact hL.mul (((((hp.measurable.comp hPre.measurable).div hq.measurable).norm.pow_const 2).ennreal_ofReal).mul
    (hg.comp hPre.measurable))

private theorem crossoverArc_pinJacobian_mul_ratio (p q c : ℂ) (hq : q≠0) (hc : c≠0) :
    ENNReal.ofReal (‖q/c‖^2)*ENNReal.ofReal (‖p/q‖^2)=ENNReal.ofReal (‖p/c‖^2) := by
  rw [← ENNReal.ofReal_mul (sq_nonneg _),← mul_pow,← norm_mul]
  congr 3
  field_simp [hq,hc]

set_option maxHeartbeats 4500000 in
theorem lintegral_crossoverArcRestriction_pinChart_eq_ordinary
    (hW : 0<W) (U V : Finset I) (hVU : V⊆U) (H η : I→ℂ)
    {ε : ℂ} (hε : ε≠0) (s σ : ℂ) (i : I) (g : M × ℂ→ℝ≥0∞) (hg : Measurable g) :
    let p (A : M) := crossoverArcRestrictionPencilPolynomial U V A H η ε s σ
    let q := crossoverArcOrdinaryPencil (W:=W) (l:=l) ε
    let a (A : M) (u : ℂ) := (principalMinor (crossoverArcRestrictionMatrix U V A H η ε s σ u) i).det
    let b (A : M) (u : ℂ) := (principalMinor (crossoverArcRestrictionMatrix Finset.univ Finset.univ A
      (fun _ ↦ 0) (fun _ ↦ 0) ε 0 0 u) i).det
    (∫⁻ A,(∑' u : crossoverArcSimpleRoots (p A),if a A u≠0 then g (A,u) else 0) ∂matrixLaw W l)=
      ∫⁻ X,(∑' u : crossoverArcSimpleRoots (q X),if b X u≠0 then
        crossoverArcRestrictionOrdinaryMark U V H η ε s σ g (X,u) else 0) ∂matrixLaw W l := by
  intro p q a b
  let B (x : M × ℂ) := crossoverArcOrdinaryPinMatrix U V x.1 H η ε s σ x.2
  let q' (x : M × ℂ) := (q x.1).derivative.eval x.2
  let g' (x : M × ℂ) := if q' (B x,x.2)≠0 then g x else 0
  let K := crossoverArcRestrictionOrdinaryMark U V H η ε s σ g
  have hK : Measurable K := measurable_crossoverArcRestrictionOrdinaryMark U V hVU H η ε s σ hg
  have hB : Continuous B := continuous_fst.add
    ((continuous_crossoverArcOrdinaryPinOffset U V H η ε s σ).matrix_diagonal.comp continuous_snd)
  have hq' : Continuous q' := (continuous_crossoverArcRestriction_fixedParameters_rootData
    Finset.univ Finset.univ (Finset.Subset.refl _) (fun _ : I ↦ 0) (fun _ : I ↦ 0) ε 0 0).2.1
  have hqB : Measurable (fun x : M × ℂ ↦ q' (B x,x.2)) :=
    hq'.measurable.comp ((hB.prodMk continuous_snd).measurable)
  have hg' : Measurable g' := Measurable.ite
    (measurableSet_eq_fun hqB (measurable_const (a:=(0:ℂ)))).compl hg measurable_const
  have he : (∫⁻ A,(∑' u : crossoverArcSimpleRoots (p A),if a A u≠0 then g (A,u) else 0)
        ∂matrixLaw W l)=
      ∫⁻ A,(∑' u : crossoverArcSimpleRoots (p A),if a A u≠0 then g' (A,u) else 0) ∂matrixLaw W l := by
    apply lintegral_congr_ae
    filter_upwards [ae_crossoverArcRestrictionPencil_ordinaryDerivative_ne hW U V hVU H η hε s σ] with A hA
    apply tsum_congr
    intro u
    have hp := hA u u.property.1
    change q' (B (A,u),u)≠0 at hp
    change _=(if a A u≠0 then (if q' (B (A,u),u)≠0 then g (A,u) else 0) else 0)
    rw [ite_eq_left hp]
  rw [he,lintegral_crossoverArcRestriction_pinChart hW U V hVU H η ε s σ i g' hg']
  dsimp only [q,crossoverArcOrdinaryPencil]
  rw [lintegral_crossoverArcRestriction_pinChart hW Finset.univ Finset.univ
    (Finset.Subset.refl _) (fun _ : I ↦ 0) (fun _ : I ↦ 0) ε 0 0 i K hK]
  apply lintegral_congr
  intro u
  let j := crossoverArcDiagonalCoordinate i
  let γ := ((6*(W:ℝ≥0))⁻¹)
  let ν := Measure.pi (fun _ : RowOffPin j ↦ entryLaw W)
  let δ := crossoverArcOrdinaryPinOffset U V H η ε s σ u
  let Δ (k : RowOffPin j) := crossoverArcDiagonalSampleOffset δ k
  let A₀ (y : RowOffPin j→ℂ) := assemble (insertPinnedRow j (y,0))
  let d (y : RowOffPin j→ℂ) := crossoverArcRestrictionPinnedDiagonal U V (A₀ y) H η ε s σ u i
  let e (y : RowOffPin j→ℂ) := crossoverArcRestrictionPinnedDiagonal Finset.univ Finset.univ (A₀ y)
    (fun _ ↦ 0) (fun _ ↦ 0) ε 0 0 u i
  let X (y : RowOffPin j→ℂ) := addPinDiagonal (A₀ y) i (e y)
  let Y (y : RowOffPin j→ℂ) := addPinDiagonal (A₀ y) i (d y)
  let Aback (X : M) := X-Matrix.diagonal δ
  let J (X : M) := ENNReal.ofReal (‖(p (Aback X)).derivative.eval u/q' (X,u)‖^2)
  let F (y : RowOffPin j→ℂ) := circularGaussianDensity γ (e y)*
    (circularGaussianShiftLikelihood γ (-δ i) (e y)*
      (ENNReal.ofReal (‖q' (X y,u)/b (A₀ y) u‖^2)*(J (X y)*g (Aback (X y),u))))
  have hγ : 0<γ := by
    have hW' : (0:ℝ≥0)<W := by exact_mod_cast hW
    exact inv_pos.mpr (by positivity)
  have hA₀ : Continuous A₀ := (continuous_assemble W l).comp
    ((continuous_insertPinnedRow j).comp (continuous_id.prodMk continuous_const))
  obtain ⟨hO,_,hC⟩ := continuous_crossoverArcRestriction_fixedParameters_rootData
    Finset.univ Finset.univ (Finset.Subset.refl _) (fun _ : I ↦ 0) (fun _ : I ↦ 0) ε 0 0
  have hBase : Continuous (fun y : RowOffPin j→ℂ ↦ (A₀ y,u)) := hA₀.prodMk continuous_const
  have heM : Measurable e := ((hO.comp hBase).measurable.neg.div (((hC i).comp hBase).measurable))
  have hAsm : Continuous (fun x : (RowOffPin j→ℂ) × ℂ ↦ assemble (insertPinnedRow j x)) :=
    (continuous_assemble W l).comp (continuous_insertPinnedRow j)
  have hXM : Measurable X := by
    have hEq (y : RowOffPin j→ℂ) : X y=assemble (insertPinnedRow j (y,e y)) :=
      addPinDiagonal_assemble_insertPinnedRow i y (e y)
    rw [show X=(fun y ↦ assemble (insertPinnedRow j (y,e y))) from funext hEq]
    exact hAsm.measurable.comp (measurable_id.prodMk heM)
  have hXpair : Measurable (fun y : RowOffPin j→ℂ ↦ (X y,u)) :=
    hXM.prodMk measurable_const
  have hBack : Continuous Aback := continuous_id.sub continuous_const
  have hBackPair : Measurable (fun y : RowOffPin j→ℂ ↦ (Aback (X y),u)) :=
    (hBack.measurable.comp hXM).prodMk measurable_const
  have hp' := (continuous_crossoverArcRestriction_fixedParameters_rootData U V hVU H η ε s σ).2.1
  have hJ : Measurable (fun y : RowOffPin j→ℂ ↦ J (X y)) :=
    (((hp'.measurable.comp hBackPair).div (hq'.measurable.comp hXpair)).norm.pow_const 2).ennreal_ofReal
  have hF : Measurable F := ((measurable_circularGaussianDensity γ).comp heM).mul
    (((measurable_circularGaussianShiftLikelihood γ (-δ i)).comp heM).mul
      ((((hq'.measurable.comp hXpair).div ((hC i).measurable.comp hBase.measurable)).norm.pow_const 2).ennreal_ofReal.mul
        (hJ.mul (hg.comp hBackPair))))
  change (∫⁻ y,circularGaussianDensity γ (d y)*
      (ENNReal.ofReal (‖(p (Y y)).derivative.eval u/a (A₀ y) u‖^2)*g' (Y y,u)) ∂ν)=
    ∫⁻ y,circularGaussianDensity γ (e y)*
      (ENNReal.ofReal (‖q' (X y,u)/b (A₀ y) u‖^2)*K (X y,u)) ∂ν
  calc
    _ = ∫⁻ y,F (y+Δ) ∂ν := by
      apply lintegral_congr
      intro y
      obtain ⟨hc,hs⟩ := crossoverArcOrdinaryPin_solves_shifted_restriction U V hVU H η ε s σ u i y
      have hc' : b (A₀ (y+Δ)) u=a (A₀ y) u := hc
      by_cases h0 : a (A₀ y) u=0
      · simp [F,hc',h0]
      · obtain ⟨hd,hX⟩ := hs h0
        have hd' : e (y+Δ)=d y+δ i := hd
        have hX' : X (y+Δ)=B (Y y,u) := hX
        have hPre : Aback (X (y+Δ))=Y y := by
          rw [hX']
          unfold Aback B crossoverArcOrdinaryPinMatrix
          exact add_sub_cancel_right _ _
        have hDen := circularGaussianDensity_mul_shiftLikelihood hγ (-δ i) (e (y+Δ))
        rw [hd',← sub_eq_add_neg,add_sub_cancel_right] at hDen
        by_cases hn : q' (X (y+Δ),u)=0
        · have hn' : q' (B (Y y,u),u)=0 := by rwa [hX'] at hn
          simp [F,g',hn,hn']
        · have hn' : q' (B (Y y,u),u)≠0 := by rwa [hX'] at hn
          unfold F J g'
          rw [hc',hPre,ite_eq_left hn']
          have hJc := crossoverArc_pinJacobian_mul_ratio ((p (Y y)).derivative.eval u)
            (q' (X (y+Δ),u)) (a (A₀ y) u) hn h0
          have hJg := congrArg (fun t : ℝ≥0∞ ↦ t*g (Y y,u)) hJc
          simp only [mul_assoc] at hJg
          have hDen' : circularGaussianDensity γ (e (y+Δ))*
              circularGaussianShiftLikelihood γ (-δ i) (e (y+Δ))=circularGaussianDensity γ (d y) := by
            simpa only [hd'] using hDen
          rw [hJg,← mul_assoc (circularGaussianDensity γ (e (y+Δ)))
            (circularGaussianShiftLikelihood γ (-δ i) (e (y+Δ))),hDen']
    _ = ∫⁻ y,(∏ k : RowOffPin j,circularGaussianShiftLikelihood γ (-Δ k) (y k))*F y ∂ν :=
      lintegral_crossoverArc_offPin_shift hW i δ F hF
    _ = _ := by
      apply lintegral_congr
      intro y
      have hl : crossoverArcOrdinaryPinLikelihood δ (X y)=
          (∏ k : RowOffPin j,circularGaussianShiftLikelihood γ (-Δ k) (y k))*
            circularGaussianShiftLikelihood γ (-δ i) (e y) := by
        unfold X A₀
        rw [addPinDiagonal_assemble_insertPinnedRow]
        exact crossoverArcOrdinaryPinLikelihood_split i δ y (e y)
      unfold K crossoverArcRestrictionOrdinaryMark
      change _=circularGaussianDensity γ (e y)*
        (ENNReal.ofReal (‖q' (X y,u)/b (A₀ y) u‖^2)*
          (crossoverArcOrdinaryPinLikelihood δ (X y)*(J (X y)*g (Aback (X y),u))))
      rw [hl]
      unfold F
      ac_rfl

end NHBandPoisson
