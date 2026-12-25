module

public import NHBandPoisson.GrowingDensityRingDiagonalResponse
public import NHBandPoisson.OpenKernelBlockDensity
public import NHBandPoisson.OpenResolventEndpointColumn

/-! In the central-row reduction, the Gaussian variance gives the
factor `exp (-W*t*u)` from the actual deleted-row kernel vector. -/

@[expose] public noncomputable section

open MeasureTheory Matrix
open Set
open scoped NNReal

namespace NHBandPoisson

abbrev growingDensityOpenRowSupport (W r : ℕ) : BoxEntrySupport W r :=
  fun p ↦ OpenAdjacent p.1.1 p.2.1

def growingDensityPinShare {W r : ℕ} (v : BandVector W r) (i : Site W r) : ℝ :=
  ‖v i‖^2/blockMass v i.1

def growingDensityPinTilt {W r : ℕ} (z : ℂ) (v : BandVector W r) (i : Site W r) : ℝ :=
  3*‖z‖^2/(openKernelNeighborMass v i.1/blockMass v i.1)

theorem growingDensityPinShare_pinned_mem_Ioc {W r : ℕ}
    (A : BandMatrix W r) (z : ℂ) (i : Site W r) :
    growingDensityPinShare (pinnedRowCandidate A z i) i ∈ Ioc 0 1 := by
  let v := pinnedRowCandidate A z i
  have hPin : v i=1 := pinnedRowCandidate_at_pin A z i
  have hMass : 0<blockMass v i.1 := blockMass_pinnedRowCandidate_pos A z i
  have hSquare : ‖v i‖^2≤blockMass v i.1 := by
    unfold blockMass
    exact Finset.single_le_sum (f:=fun j : Fin W ↦ ‖v (i.1,j)‖^2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i.2)
  unfold growingDensityPinShare
  have hNorm : 0<‖v i‖^2 := by rw [hPin,norm_one,one_pow]; norm_num
  exact ⟨div_pos hNorm hMass,(div_le_one₀ hMass).mpr hSquare⟩

theorem growingDensityPinTilt_pinned_mem_Icc {W r : ℕ}
    (A : BandMatrix W r) (z : ℂ) (i : Site W r) :
    growingDensityPinTilt z (pinnedRowCandidate A z i) i ∈ Icc 0 (3*‖z‖^2) := by
  let v := pinnedRowCandidate A z i
  have hMass : 0<blockMass v i.1 := blockMass_pinnedRowCandidate_pos A z i
  have hRatio : 1≤openKernelNeighborMass v i.1/blockMass v i.1 :=
    (one_le_div hMass).mpr (blockMass_le_openKernelNeighborMass _ _)
  unfold growingDensityPinTilt
  exact ⟨div_nonneg (by positivity) (zero_le_one.trans hRatio),div_le_self (by positivity) hRatio⟩

theorem growingDensityPinResponse_badEvent_bound {W r : ℕ}
    (A : BandMatrix W r) (z : ℂ) (i : Site W r) :
    let v := pinnedRowCandidate A z i
    |1-Real.exp (-(W:ℝ)*growingDensityPinTilt z v i*growingDensityPinShare v i)|≤3*(W:ℝ)*‖z‖^2 := by
  intro v
  let t := growingDensityPinTilt z v i
  let u := growingDensityPinShare v i
  have ht : t∈Icc 0 (3*‖z‖^2) := growingDensityPinTilt_pinned_mem_Icc A z i
  have hu : u∈Ioc 0 1 := growingDensityPinShare_pinned_mem_Ioc A z i
  have hWU : 0≤(W:ℝ)*t*u := mul_nonneg (mul_nonneg (by positivity) ht.1) hu.1.le
  have hExp : Real.exp (-(W:ℝ)*t*u)≤1 := by
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    simpa only [neg_mul] using neg_nonpos.mpr hWU
  have hUpper : (W:ℝ)*t*u≤(W:ℝ)*(3*‖z‖^2) :=
    (mul_le_of_le_one_right (mul_nonneg (by positivity) ht.1) hu.2).trans
      (mul_le_mul_of_nonneg_left ht.2 (by positivity))
  change |1-Real.exp (-(W:ℝ)*t*u)|≤_
  rw [abs_of_nonneg (sub_nonneg.mpr hExp)]
  have h := Real.add_one_le_exp (-(W:ℝ)*t*u)
  simp only [neg_mul] at h ⊢
  linarith only [h,hUpper]

theorem exteriorRowComponentVariance_open_eq_neighborMass {W r : ℕ} (z : ℂ) (i : Site W r)
    (y : BoxRowExterior (growingDensityOpenRowSupport W r) i→ℂ) :
    let v := pinnedRowCandidate (assembleBoxRowExterior (growingDensityOpenRowSupport W r) i y) z i
    (exteriorRowComponentVariance (growingDensityOpenRowSupport W r) z i y:ℝ)=openKernelNeighborMass v i.1/(6*(W:ℝ)) := by
  intro v
  let e : BoxRowColumns (growingDensityOpenRowSupport W r) i ≃ OpenNeighborBlock i.1×Fin W :=
    ⟨fun j ↦ (⟨j.val.1,j.property⟩,j.val.2),fun j ↦ ⟨(j.1.val,j.2),j.1.property⟩,
      fun _ ↦ rfl,fun _ ↦ rfl⟩
  have hEq : (∑ j : BoxRowColumns (growingDensityOpenRowSupport W r) i,‖v j.val‖^2)=openKernelNeighborMass v i.1 := by
    calc
      _ = ∑ p : OpenNeighborBlock i.1×Fin W, ‖v (p.1.val,p.2)‖^2 := by
        exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
      _ = _ := by rw [Fintype.sum_prod_type]; rfl
  unfold exteriorRowComponentVariance gaussianRowActionVariance
  simp only [NNReal.coe_sum,NNReal.coe_mul,NNReal.coe_inv,NNReal.coe_ofNat,NNReal.coe_natCast,
    NNReal.coe_pow,coe_nnnorm,← Finset.mul_sum]
  change (6*(W:ℝ))⁻¹*(∑ j : BoxRowColumns (growingDensityOpenRowSupport W r) i,‖v j.val‖^2)=_
  rw [hEq,div_eq_mul_inv,mul_comm]

theorem growingDensityPinTilt_mul_share_eq {W r : ℕ} (hW : 0<W) (z : ℂ) (i : Site W r)
    (y : BoxRowExterior (growingDensityOpenRowSupport W r) i→ℂ) :
    let v := pinnedRowCandidate (assembleBoxRowExterior (growingDensityOpenRowSupport W r) i y) z i
    (W:ℝ)*growingDensityPinTilt z v i*growingDensityPinShare v i=
      ‖z‖^2/(2*(exteriorRowComponentVariance (growingDensityOpenRowSupport W r) z i y:ℝ)) := by
  intro v
  have hPin : v i=1 := pinnedRowCandidate_at_pin _ z i
  have hMass : 0<blockMass v i.1 := blockMass_pinnedRowCandidate_pos _ z i
  have hSum : 0<openKernelNeighborMass v i.1 := hMass.trans_le (blockMass_le_openKernelNeighborMass _ _)
  have hWidth : (W:ℝ)≠0 := by exact_mod_cast hW.ne'
  rw [exteriorRowComponentVariance_open_eq_neighborMass z i y]
  change (W:ℝ)*growingDensityPinTilt z v i*growingDensityPinShare v i=
    ‖z‖^2/(2*(openKernelNeighborMass v i.1/(6*(W:ℝ))))
  unfold growingDensityPinTilt growingDensityPinShare
  rw [hPin,norm_one,one_pow]
  field_simp [hWidth,hMass.ne',hSum.ne']
  ring

theorem re_exteriorGaussianRowAverage_open_eq_pinTilt {W r : ℕ} (hW : 0<W) (z : ℂ) (i : Site W r) :
    (exteriorGaussianRowAverage (growingDensityOpenRowSupport W r) z i).re =
      ∫ y : BoxRowExterior (growingDensityOpenRowSupport W r) i→ℂ,
        let v := pinnedRowCandidate (assembleBoxRowExterior (growingDensityOpenRowSupport W r) i y) z i
        Real.exp (-(W:ℝ)*growingDensityPinTilt z v i*growingDensityPinShare v i)
      ∂Measure.pi (fun _ : BoxRowExterior (growingDensityOpenRowSupport W r) i ↦ entryLaw W) := by
  let γ := Measure.pi (fun _ : BoxRowExterior (growingDensityOpenRowSupport W r) i ↦ entryLaw W)
  let v (y : BoxRowExterior (growingDensityOpenRowSupport W r) i→ℂ) := pinnedRowCandidate (assembleBoxRowExterior (growingDensityOpenRowSupport W r) i y) z i
  let g (y : BoxRowExterior (growingDensityOpenRowSupport W r) i→ℂ) :=
    Real.exp (-‖z‖^2/(2*(exteriorRowComponentVariance (growingDensityOpenRowSupport W r) z i y:ℝ)))
  have hV : Measurable v := (measurable_pinnedRowCandidate_fixedParameter z i).comp
    (continuous_assembleBoxRowExterior (growingDensityOpenRowSupport W r) i).measurable
  have hM : Measurable g := by
    have hB : Measurable (fun y ↦ (exteriorRowComponentVariance (growingDensityOpenRowSupport W r) z i y:ℝ)) := by
      simp only [exteriorRowComponentVariance,gaussianRowActionVariance,NNReal.coe_sum,NNReal.coe_mul,
        NNReal.coe_pow,coe_nnnorm]
      exact Finset.measurable_fun_sum _ fun j _ ↦ measurable_const.mul (((hV.eval (a:=j.val)).norm).pow_const 2)
    exact Real.continuous_exp.measurable.comp (measurable_const.div (hB.const_mul 2))
  have hI : Integrable (fun y ↦ (g y:ℂ)) γ := by
    refine (integrable_const (1:ℝ)).mono' ((Complex.continuous_ofReal.measurable.comp hM).aestronglyMeasurable) ?_
    apply ae_of_all
    intro y
    change ‖(g y:ℂ)‖≤1
    rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _),← Real.exp_zero]
    exact Real.exp_le_exp.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  unfold exteriorGaussianRowAverage
  change (∫ y,(g y:ℂ) ∂γ).re=_
  have hRe : (∫ y,(g y:ℂ).re ∂γ)=(∫ y,(g y:ℂ) ∂γ).re := integral_re hI
  rw [← hRe]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  simp only [Complex.ofReal_re]
  have hEq := growingDensityPinTilt_mul_share_eq hW z i y
  change g y=Real.exp (-(W:ℝ)*growingDensityPinTilt z (v y) i*growingDensityPinShare (v y) i)
  unfold g
  rw [neg_div,neg_mul,neg_mul,hEq]

theorem exists_growingDensityReferenceRing_diskFraction_pinTilt_error {δ : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ K>0, ∃ C>0, ∀ κ≥K, ∀ W : ℕ, 0<W → ∀ j : Fin W, ∀ z∈bulk δ,
      let r := growingDensityReferencePathBlocks κ W
      let i := growingDensityReferencePin κ j
      let P := growingDensityOpenRowSupport W r
      |ringSpectralDiskFraction W (growingDensityReferenceRingBlocks κ W) (‖z‖^2)-
        (1-∫ y : BoxRowExterior P i→ℂ,
          let v := pinnedRowCandidate (assembleBoxRowExterior P i y) z i
          Real.exp (-(W:ℝ)*growingDensityPinTilt z v i*growingDensityPinShare v i)
          ∂Measure.pi (fun _ : BoxRowExterior P i ↦ entryLaw W))|≤C*(W:ℝ)⁻¹^5 := by
  obtain ⟨K,hK,C,hC,hLoc⟩ := exists_growingDensityReferenceRing_openRow_error hδ hδ'
  refine ⟨K,hK,C,hC,?_⟩
  intro κ hκ W hW j z hz r i P
  rw [← re_exteriorGaussianRowAverage_open_eq_pinTilt hW z i]
  exact hLoc κ hκ W hW j z hz

end NHBandPoisson
