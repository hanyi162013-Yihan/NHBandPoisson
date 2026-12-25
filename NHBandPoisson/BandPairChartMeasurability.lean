module

public import NHBandPoisson.BandPairChartDerivative
public import NHBandPoisson.GaussianRowMark

/-! Global measurability of the rational pair chart, including its
values outside the full-rank set. -/

@[expose] public section

open MeasureTheory

namespace NHBandPoisson

variable {W ℓ : ℕ} {G : BandPairSupport ℓ}

set_option maxHeartbeats 1800000 in
theorem measurable_bandPinnedPairChartRows (q : BandPairPivots G W) (i : Site W ℓ) :
    Measurable (bandPinnedPairChartRows q i) := by
  let X := BandPairChartCoordinates q
  apply measurable_pi_iff.mpr
  intro r
  apply measurable_pi_iff.mpr
  intro j
  let J := BandPairActive G r
  let p := bandPairDiagonalLabel G r
  let v (x : X) := bandPairRestrictedVector G (pinnedVector i x.1.1) r
  let w (x : X) := bandPairRestrictedVector G (pinnedVector i x.1.2) r
  let b (x : X) := bandPairZeroFill q x.2 r
  have hv : Measurable v :=
    measurable_pi_iff.mpr (fun k ↦
      ((continuous_pinnedVector i).measurable.eval (a := k.val)).comp measurable_fst.fst)
  have hw : Measurable w :=
    measurable_pi_iff.mpr (fun k ↦
      ((continuous_pinnedVector i).measurable.eval (a := k.val)).comp measurable_fst.snd)
  have hb : Measurable b := by
    apply measurable_pi_iff.mpr
    intro k
    by_cases h : k≠bandPairDiagonalLabel G r ∧ k≠q r
    · simp only [b,bandPairZeroFill,dite_eq_left h]
      let k' : BandPairFreeLabel q r := ⟨k,h⟩
      exact (measurable_pi_apply k').comp ((measurable_pi_apply r).comp measurable_snd)
    · simp only [b,bandPairZeroFill,dite_eq_right h]
      exact measurable_const
  let d (x : X) := twoRowPivotDet (v x) (w x) p (q r)
  let u (x : X) := x.1.1 i * v x p-gaussianRowAction (v x) (b x)
  let t (x : X) := x.1.2 i * w x p-gaussianRowAction (w x) (b x)
  let F (x : X) := (u x*w x (q r)-t x*v x (q r))/d x
  let G (x : X) := (v x p*t x-w x p*u x)/d x
  have hD : Measurable d := (continuous_twoRowPivotDet p (q r)).measurable.comp (hv.prodMk hw)
  have hU : Measurable u := (((measurable_pi_apply i).comp measurable_fst.fst).mul
    (hv.eval (a := p))).sub (continuous_gaussianRowAction_joint.measurable.comp (hv.prodMk hb))
  have hT : Measurable t := (((measurable_pi_apply i).comp measurable_fst.snd).mul
    (hw.eval (a := p))).sub (continuous_gaussianRowAction_joint.measurable.comp (hw.prodMk hb))
  have hF : Measurable F := ((hU.mul (hw.eval (a := q r))).sub (hT.mul (hv.eval (a := q r)))).div hD
  have hG : Measurable G := (((hv.eval (a := p)).mul hT).sub ((hw.eval (a := p)).mul hU)).div hD
  have hSingle (k : J) {H : X → ℂ} (hH : Measurable H) :
      Measurable (fun x : X ↦ (Pi.single k (H x) : J → ℂ) j) := by
    by_cases h : j=k
    · simp only [h,Pi.single_eq_same]
      exact hH
    · simp only [Pi.single_eq_of_ne h]
      exact measurable_const
  change Measurable (fun x : X ↦ b x j+(Pi.single p (F x) : J → ℂ) j+(Pi.single (q r) (G x) : J → ℂ) j)
  exact ((hb.eval (a := j)).add (hSingle p hF)).add (hSingle (q r) hG)

theorem measurable_bandPinnedPairChart (q : BandPairPivots G W) (i : Site W ℓ) :
    Measurable (bandPinnedPairChart q i) :=
  (bandPairSplitRowsContinuousLinear q).continuous.measurable.comp (measurable_bandPinnedPairChartRows q i)

theorem measurable_bandPinnedPairMatrix (q : BandPairPivots G W) (i : Site W ℓ) :
    Measurable (bandPinnedPairMatrix q i) :=
  (continuous_assembleBandPairRows G).measurable.comp (measurable_bandPinnedPairChartRows q i)

end NHBandPoisson
