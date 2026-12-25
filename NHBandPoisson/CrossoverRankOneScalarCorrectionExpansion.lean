module

public import NHBandPoisson.CrossoverRankOneScalarCorrection
public import NHBandPoisson.CrossoverScalarActionFifthMoment
public import NHBandPoisson.CrossoverScalarCubicActionPathLimit
public import NHBandPoisson.CrossoverScalarQuarticShift

/-! The two scalar corrections have opposite real quartic terms,
and the angular cubic appears with an imaginary coefficient. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped BigOperators

namespace NHBandPoisson

def crossoverRankOneScalarQuarticAction {L : ℕ} (q W : ℝ) (z : Fin L → ℝ) : ℝ :=
  W*(∑ i, crossoverScalarActionQuartic q (z ((finRotate L).symm i)) (z i))

def crossoverRankOneScalarCubicAction {L : ℕ} (q W : ℝ) (z : Fin L → ℝ) : ℝ :=
  W*(∑ i, crossoverScalarActionCubic q (z ((finRotate L).symm i)) (z i))

def crossoverRankOneAngularLogSum {L : ℕ} (y : Fin L → ℝ) : ℂ :=
  ∑ i, Complex.log (crossoverRankOneAngularFactor (y ((finRotate L).symm i)) (y i))

theorem abs_crossoverRankOnePositiveScalarCorrection_sub_cubic_quartic_le
    {L : ℕ} {q W : ℝ} (hW : 0≤W) (b : Fin L → ℝ) :
    |crossoverRankOnePositiveScalarCorrection q W b-
      (-crossoverRankOneScalarCubicAction q W b-crossoverRankOneScalarQuarticAction q W b)| ≤
      W*(∑ i, crossoverPositiveScalarQuarticRemainderNorm q (b ((finRotate L).symm i)) (b i)) := by
  let e := (finRotate L).symm
  let P (i : Fin L) := crossoverScalarFrameStepEnergy q (b (e i)) (b i)
  let Q (i : Fin L) := crossoverScalarActionQuadratic q (b (e i)) (b i)
  let C (i : Fin L) := crossoverScalarActionCubic q (b (e i)) (b i)
  let R (i : Fin L) := crossoverScalarActionQuartic q (b (e i)) (b i)
  change |-W*(∑ i, (P i-Q i))-(-(W*(∑ i, C i))-W*(∑ i, R i))|≤_
  have h : -W*(∑ i, (P i-Q i))-(-(W*(∑ i, C i))-W*(∑ i, R i)) =
      -W*(∑ i, (P i-(Q i+C i+R i))) := by
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib]
    ring
  rw [h,abs_mul,abs_neg,abs_of_nonneg hW]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hW

theorem norm_crossoverRankOneAngularScalarCorrection_sub_cubic_quartic_log_le
    {L : ℕ} {q W : ℝ} (hW : 0≤W) (y : Fin L → ℝ) :
    ‖crossoverRankOneAngularScalarCorrection q W y-
      (Complex.I*(crossoverRankOneScalarCubicAction q W y:ℂ)+
        (crossoverRankOneScalarQuarticAction q W y:ℂ)-crossoverRankOneAngularLogSum y)‖ ≤
      W*(∑ i, crossoverCompactScalarQuarticRemainderNorm q (y ((finRotate L).symm i)) (y i)) := by
  let e := (finRotate L).symm
  let T (i : Fin L) := crossoverRankOneAngularFactor (y (e i)) (y i)
  let P (i : Fin L) := Complex.log (T i)+(q:ℂ)*((T i)⁻¹-1)
  let Q (i : Fin L) := (crossoverScalarActionQuadratic q (y (e i)) (y i):ℂ)
  let C (i : Fin L) := (crossoverScalarActionCubic q (y (e i)) (y i):ℂ)
  let R (i : Fin L) := (crossoverScalarActionQuartic q (y (e i)) (y i):ℂ)
  let D (i : Fin L) := Complex.I*(((1-q)*(y (e i)-y i)/3:ℝ):ℂ)
  have hD : ∑ i, D i=0 := by
    unfold D
    simp only [← Finset.mul_sum,← Complex.ofReal_sum,← Finset.sum_div,
      Finset.sum_sub_distrib,Equiv.sum_comp e y,sub_self,mul_zero,zero_div,Complex.ofReal_zero]
  have hA : crossoverRankOneAngularScalarCorrection q W y=
      (W:ℂ)*(∑ i, (P i+Q i))-crossoverRankOneAngularLogSum y := by
    unfold crossoverRankOneAngularScalarCorrection crossoverRankOneAngularLogSum
    change (∑ i, ((W:ℂ)*P i-Complex.log (T i)+(W:ℂ)*Q i))=
      (W:ℂ)*(∑ i, (P i+Q i))-(∑ i, Complex.log (T i))
    simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
    ring
  have hR :
      crossoverRankOneAngularScalarCorrection q W y-
        (Complex.I*(crossoverRankOneScalarCubicAction q W y:ℂ)+
          (crossoverRankOneScalarQuarticAction q W y:ℂ)-crossoverRankOneAngularLogSum y) =
      (W:ℂ)*(∑ i, (P i-(D i-Q i+Complex.I*C i+R i))) := by
    rw [hA]
    unfold crossoverRankOneScalarCubicAction crossoverRankOneScalarQuarticAction
    push_cast
    change _- (Complex.I*((W:ℂ)*(∑ i, C i))+(W:ℂ)*(∑ i, R i)-_)=_
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,hD]
    ring
  rw [hR,norm_mul,Complex.norm_real,Real.norm_of_nonneg hW]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) hW

theorem crossoverRankOneScalarQuarticAction_reference_eq {l : ℕ} (q : ℝ) {W : ℝ}
    (hW : 0<W) (d : ℝ) (x : Fin (l+1) → ℝ) :
    crossoverRankOneScalarQuarticAction q W (fun i ↦ crossoverRankOneScalarReference q W x i+d) =
      crossoverShiftedPinnedScalarQuarticAverage q W (Real.sqrt W*d) x := by
  let L := l+1
  let e := (finRotate L).symm
  let f := crossoverFilteredInnovation e (Finset.range L)
    (crossoverPinnedScalarFilter L (crossoverScalarARWeight q L)) x
  let u := Real.sqrt W
  have hu : 0<u := Real.sqrt_pos.mpr hW
  have he : u^2=W := Real.sq_sqrt hW.le
  have hZ (i : Fin L) : crossoverRankOneScalarReference q W x i+d=(f i+u*d)/u := by
    change f i/u+d=(f i+u*d)/u
    field_simp [hu.ne']
  have hScale (p x : ℝ) :
      crossoverScalarActionQuartic q (p/u) (x/u) = crossoverScalarActionQuartic q p x/u^4 := by
    unfold crossoverScalarActionQuartic
    field_simp [hu.ne']
  unfold crossoverRankOneScalarQuarticAction
  simp_rw [hZ,hScale]
  rw [← Finset.sum_div]
  change W*((∑ i, crossoverScalarActionQuartic q (f (e i)+u*d) (f i+u*d))/u^4)=
    (∑ i, crossoverScalarActionQuartic q (f (e i)+u*d) (f i+u*d))/W
  rw [← he]
  field_simp [hu.ne']

theorem crossoverRankOneScalarQuarticAction_reference_eq_unshifted {l : ℕ} (q : ℝ) {W : ℝ}
    (hW : 0<W) (x : Fin (l+1) → ℝ) :
    crossoverRankOneScalarQuarticAction q W (crossoverRankOneScalarReference q W x) =
      crossoverPinnedScalarQuarticAverage q W x := by
  simpa only [mul_zero,add_zero,crossoverShiftedPinnedScalarQuarticAverage,
    crossoverPinnedScalarQuarticAverage] using crossoverRankOneScalarQuarticAction_reference_eq q hW 0 x

end NHBandPoisson
