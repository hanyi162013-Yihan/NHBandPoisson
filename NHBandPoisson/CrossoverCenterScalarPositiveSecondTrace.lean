module

public import NHBandPoisson.CrossoverCenterScalarPositiveTrace

/-! The local second trace in the center positive direction is an
exact combination of the squared increments and the adjacent products. -/

@[expose] public noncomputable section

open Matrix
open scoped Fin.CommRing

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "next" => finRotate (l+1)
local notation "prev" => Equiv.symm (finRotate (l+1))

set_option maxHeartbeats 5900000 in
theorem trace_ginibreCenterInverse_mul_scalarPositiveSecond (b : J→ℝ) :
    let G := ginibreFlatAugmentedSiteEdge (l+1) 0
    let S := ∑ i : J, (b i)^2
    let T := ∑ i : J, b i*b (next i)
    (G⁻¹*crossoverCenterScalarPositiveSecond b).trace =
      G⁻¹ (.inr 0) (.inr 0)*(((2*S/9-5*T/9)/9:ℝ):ℂ)+
      (G⁻¹ (.inr 1) (.inr 0)+G⁻¹ (.inr (-1)) (.inr 0))*(((S/72-2*T/9)/9:ℝ):ℂ) := by
  intro G S T
  let Q (i : J) := crossoverScalarPositiveEdgeQuadratic (b (prev i)) (b i)
  have hPair : (∑ i : J, b (prev i)*b i)=T := by
    change (∑ i : J, b (prev i)*b i)=∑ i : J, b i*b (next i)
    conv_lhs => rw [← Equiv.sum_comp next]
    simp only [Equiv.symm_apply_apply]
  have hPoly (u v w : ℝ) : (∑ i : J, (u*(b (prev i))^2+v*(b (prev i)*b i)+w*(b i)^2))=
      (u+w)*S+v*T := by
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,hPair]
    rw [Equiv.sum_comp prev (fun i ↦ (b i)^2)]
    change u*S+v*T+w*S=(u+w)*S+v*T
    ring
  have hQ₁ : (∑ i : J,(Q i).1)= -S/18-T/9 := by
    have h (i : J) : (Q i).1=(-(1:ℝ)/9)*(b (prev i))^2+
        (-(1:ℝ)/9)*(b (prev i)*b i)+(1/18)*(b i)^2 := by
      unfold Q crossoverScalarPositiveEdgeQuadratic
      dsimp only
      ring
    simp only [h,hPoly]
    ring
  have hQ₂ : (∑ i : J,(Q i).2.1)= S/72-2*T/9 := by
    have h (i : J) : (Q i).2.1=(-(7:ℝ)/72)*(b (prev i))^2+
        (-(2:ℝ)/9)*(b (prev i)*b i)+(1/9)*(b i)^2 := by
      unfold Q crossoverScalarPositiveEdgeQuadratic
      dsimp only
      ring
    simp only [h,hPoly]
    ring
  have hQ₃ : (∑ i : J,(Q i).2.2)= 5*S/18-4*T/9 := by
    have h (i : J) : (Q i).2.2=(1/18:ℝ)*(b (prev i))^2+
        (-(4:ℝ)/9)*(b (prev i)*b i)+(2/9)*(b i)^2 := by
      unfold Q crossoverScalarPositiveEdgeQuadratic
      dsimp only
      ring
    simp only [h,hPoly]
    ring
  unfold crossoverCenterScalarPositiveSecond
  rw [Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add,
    trace_ginibreCenterInverse_mul_scalarEdgeOffset 0,
    trace_ginibreCenterInverse_mul_scalarEdgeOffset 1,
    trace_ginibreCenterInverse_mul_scalarEdgeOffset (-1)]
  change G⁻¹ (.inr 0) (.inr 0)*(∑ i : J, ((((Q (next i)).1+(Q i).2.2)/9:ℝ):ℂ))+
    G⁻¹ (.inr 1) (.inr 0)*(∑ i : J, (((Q (next i)).2.1/9:ℝ):ℂ))+
    G⁻¹ (.inr (-1)) (.inr 0)*(∑ i : J, (((Q i).2.1/9:ℝ):ℂ)) = _
  have hD : (∑ i : J, ((((Q (next i)).1+(Q i).2.2)/9:ℝ):ℂ))=
      (((2*S/9-5*T/9)/9:ℝ):ℂ) := by
    rw [← Complex.ofReal_sum]
    congr 1
    rw [← Finset.sum_div,Finset.sum_add_distrib,Equiv.sum_comp next (fun i ↦ (Q i).1),hQ₁,hQ₃]
    ring
  have hP : (∑ i : J, (((Q i).2.1/9:ℝ):ℂ))=(((S/72-2*T/9)/9:ℝ):ℂ) := by
    rw [← Complex.ofReal_sum,← Finset.sum_div,hQ₂]
  rw [hD, Equiv.sum_comp next (fun i ↦ (((Q i).2.1/9:ℝ):ℂ)), hP, add_mul]
  ring

end NHBandPoisson
