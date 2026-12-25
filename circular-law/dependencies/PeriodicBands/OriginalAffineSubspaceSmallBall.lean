module

public import PeriodicBands.ColumnChartSmallProjection
public import PeriodicBands.EntryConcentrationTensorization
public import PeriodicBands.OriginalProjectionSmallBall

/-! # The codimension small-ball bound at the start of Lemma C.7

An actual orthonormal quotient map, not an assumed concentration inequality,
produces r independent coordinate tests after conditioning on the complement.
-/

@[expose] public section
noncomputable section
open MeasureTheory Matrix Set
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem FixedEntryConcentration.coisometry_smallBall {F : Type*} {laws : F → RealEntryLaw}
    {ell δ p : ℝ} (hSmall : FixedEntryConcentration laws ell δ p)
    {r k : ℕ} (hk : 0 < k) (tags : Fin k → F) (θ : Fin k → ℝ) (hθ : ∀ j, ell ≤ θ j)
    (P : Matrix (Fin r) (Fin k) ℂ) (hP : P * P.conjTranspose = 1) (v : Fin r → ℂ) :
    (Measure.pi (fun j => (laws (tags j)).law)).real
      {x : Fin k → ℝ | ‖complexAffineVector P v (fun j => θ j * x j)‖ < δ / k} ≤ p ^ r := by
  classical
  obtain ⟨c, hc, hDet, hInv, hEntries⟩ := coisometry_has_controlled_column_inverse P hP
  let S : Set (Fin k) := Set.range c
  let er : Fin r ≃ S := Equiv.ofInjective c hc
  let e : (Fin k → ℝ) ≃ᵐ (({j // j ∉ S} → ℝ) × (S → ℝ)) :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin k => ℝ) (fun j => j ∈ S)).trans MeasurableEquiv.prodComm
  let μA := Measure.pi (fun j : S => (laws (tags j)).law)
  let μO := Measure.pi (fun j : {j // j ∉ S} => (laws (tags j)).law)
  have hFI : Subtype.fintype (fun j : Fin k => j ∈ S) = (inferInstance : Fintype S) := Subsingleton.elim _ _
  have hSplit := measurePreserving_piEquivPiSubtypeProd (fun j : Fin k => (laws (tags j)).law) (fun j => j ∈ S)
  rw [hFI] at hSplit
  have hMP : MeasurePreserving e (Measure.pi (fun j => (laws (tags j)).law)) (μO.prod μA) := by
    exact (Measure.measurePreserving_swap (μ := μA) (ν := μO)).comp hSplit
  let E0 : Set (Fin k → ℝ) := {x | ‖complexAffineVector P v (fun j => θ j * x j)‖ < δ / k}
  have hCont : Continuous (fun x : Fin k → ℝ => complexAffineVector P v (fun j => θ j * x j)) := by
    dsimp only [complexAffineVector, Matrix.mulVec, dotProduct]
    fun_prop
  have hE0 : MeasurableSet E0 := measurableSet_lt hCont.norm.measurable measurable_const
  let E := e.symm ⁻¹' E0
  have hE : MeasurableSet E := e.symm.measurable hE0
  have hSection (x : {j // j ∉ S} → ℝ) : μA.real {y | (x, y) ∈ E} ≤ p ^ r := by
    let u : S → ℂ := fun s =>
      -(∑ j : {j // j ∉ S}, maximalColumnChart P c (er.symm s) j * ((θ j * x j : ℝ) : ℂ)) -
        ((P.submatrix id c)⁻¹ *ᵥ v) (er.symm s)
    have hSub : {y : S → ℝ | (x, y) ∈ E} ⊆
        {y : S → ℝ | ∀ s : S, ‖((θ s * y s : ℝ) : ℂ) - u s‖ < δ} := by
      intro y hy s
      let z := e.symm (x, y)
      have hXY := e.apply_symm_apply (x, y)
      have hY : (fun s : S => z s) = y := congrArg Prod.snd hXY
      have hO : (fun j : {j // j ∉ S} => z j) = x := congrArg Prod.fst hXY
      have hYP (s : S) : z s = y s := congrFun hY s
      have hOP (j : {j // j ∉ S}) : z j = x j := congrFun hO j
      have hC : c (er.symm s) = s := congrArg Subtype.val (er.apply_symm_apply s)
      have hNorm : ‖WithLp.toLp 2 (P *ᵥ (fun j => ((θ j * z j : ℝ) : ℂ)) + v)‖ < δ / k := hy
      have hCoord := columnChartSmallProjection_confines_coordinates hk P c hc hDet hInv
        (fun j => ((θ j * z j : ℝ) : ℂ)) v hNorm (er.symm s)
      have hCenter : columnChartOutsideCenter P c (fun j => ((θ j * z j : ℝ) : ℂ)) v (er.symm s) = u s := by
        dsimp only [columnChartOutsideCenter, u]
        simp only [hOP]
        congr 2
      rw [hC, hYP s, hCenter] at hCoord
      exact hCoord
    have hTensor := hSmall.tensorize (fun j : S => tags j) (fun j : S => θ j) (fun j => hθ j) u
    have hCard : Fintype.card S = r := by simpa only [Fintype.card_fin] using (Fintype.card_congr er).symm
    rw [hCard] at hTensor
    exact (measureReal_mono (μ := μA) (h₂ := measure_ne_top _ _) hSub).trans hTensor
  have hOrig := congrArg ENNReal.toReal (hMP.symm.measure_preimage hE0.nullMeasurableSet)
  change (μO.prod μA).real E = (Measure.pi (fun j => (laws (tags j)).law)).real E0 at hOrig
  rw [← hOrig, product_event_real_eq_integral_sections μO μA hE]
  have h := integral_mono (section_probability_integrable μO μA hE) (integrable_const _) hSection
  simpa using h

end PeriodicBands
