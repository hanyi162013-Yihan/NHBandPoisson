module

public import NHBandPoisson.CrossoverRankOneMixedFlatGrade
public import NHBandPoisson.CrossoverRankOneFreeReferenceIntegral
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-! The flat-normalized coefficients are measurable in the scalar
increments and the regular augmented matrix. -/

@[expose] public noncomputable section

open Matrix Polynomial
open scoped BigOperators

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "I" => J ⊕ J
local notation "N" => Unit ⊕ Unit

local instance matrixSecondCountable {α β : Type*} [Countable α] [Countable β] :
    SecondCountableTopology (Matrix α β ℂ) :=
  inferInstanceAs (SecondCountableTopology (α→β→ℂ))

private theorem measurable_crossoverRankOnePhysicalMass (i : J) :
    Measurable (fun b : J→ℝ ↦ crossoverRankOnePhysicalMass b i) := by
  simp only [crossoverRankOnePhysicalMass,cyclicPrefixValues_eq_sum_prefixBonds]
  fun_prop

private theorem continuous_crossoverRankOneAngularScalar (i : J) :
    Continuous (fun y : J→ℝ ↦ crossoverRankOneAngularScalar y i) := by
  have h (y : J→ℝ) :
      crossoverRankOneAngularScalar y i=
        Complex.exp (((∑ j∈prefixBonds i,y j):ℝ)*Complex.I) := by
    let e : ℝ→Additive Circle := Circle.expHom
    have he : (∑ j∈prefixBonds i,(e ∘ y) j)=Circle.expHom (∑ j∈prefixBonds i,y j) := by
      simpa only [e,Function.comp_apply] using (map_sum Circle.expHom y (prefixBonds i)).symm
    have hPrefix : cyclicPrefixValues (e ∘ y) i =
        Circle.expHom (∑ j∈prefixBonds i,y j) :=
      (cyclicPrefixValues_eq_sum_prefixBonds_addCommGroup (e ∘ y) i).trans he
    exact (congrArg (fun u : Additive Circle ↦ ((Additive.toMul u : Circle):ℂ)) hPrefix).trans
      (Circle.coe_exp _)
  simp_rw [h]
  fun_prop

set_option maxHeartbeats 1100000 in
private theorem measurable_crossoverRankOneGaugedCutStaircase (t : ℂ) :
    Measurable (fun v : (Fin l→ℝ) × (J→ℝ) ↦ crossoverRankOneGaugedCutStaircase v.1 v.2 t) := by
  let S (x : Fin l→ℝ) := crossoverRankOneCutStaircase x t
  have hHeight (i : J) : Measurable (fun x : Fin l→ℝ ↦ crossoverCutHeight x i) := by
    simp_rw [← cyclicPrefixValues_free_eq_crossoverCutHeight,
      cyclicPrefixValues_eq_sum_prefixBonds]
    exact Finset.measurable_fun_sum _ fun j _ ↦
      (measurable_pi_apply j).comp continuous_crossoverRankOneFreeArray.measurable
  have hS : Measurable S := by
    apply Measurable.of_eval_matrix
    intro i j
    let E (i : J) (x : Fin l→ℝ) := (Real.exp ((1/2)*crossoverCutHeight x i):ℂ)
    have hE (i : J) : Measurable (E i) := Complex.ofRealCLM.continuous.measurable.comp
      (((hHeight i).const_mul (1/2)).exp)
    change Measurable (fun x ↦ t*E i x*crossoverStaircaseMinor id id i j*(E j x)⁻¹)
    exact (((hE i).const_mul t).mul_const _).mul ((hE j).inv)
  let F := (Fin l→ℝ) × (J→ℝ)
  let L (v : F) := Sum.elim (fun _ : J ↦ (1:ℂ)) (crossoverRankOneAngularScalar v.2)
  let R (v : F) := Sum.elim (star ∘ crossoverRankOneAngularScalar v.2) (fun _ : J ↦ (1:ℂ))
  have hL (i : I) : Measurable (fun v : F ↦ L v i) := by
    rcases i with i|i
    · exact measurable_const
    · exact (continuous_crossoverRankOneAngularScalar i).measurable.comp measurable_snd
  have hR (i : I) : Measurable (fun v : F ↦ R v i) := by
    rcases i with i|i
    · exact (continuous_crossoverRankOneAngularScalar i).star.measurable.comp measurable_snd
    · exact measurable_const
  have hO : Continuous (fun m : Matrix J J ℂ ↦ ginibreResidualOffDiagonal m) := by
    unfold ginibreResidualOffDiagonal
    fun_prop
  let H (v : F) := ginibreResidualOffDiagonal (S v.1)
  have hH : Measurable H := hO.measurable.comp (hS.comp measurable_fst)
  apply Measurable.of_eval_matrix
  intro i j
  change Measurable (fun v : F ↦ (Matrix.diagonal (L v)*H v*Matrix.diagonal (R v)) i j)
  simp only [Matrix.mul_diagonal,Matrix.diagonal_mul]
  have hh : Measurable (fun v : F ↦ H v i j) := hH.eval_matrix
  exact ((hL i).mul hh).mul (hR j)

private theorem measurable_crossoverPairedNormalColumns {Ω : Type*} [MeasurableSpace Ω]
    (f g : Ω → J → ℂ) (hf : ∀ i, Measurable (fun x ↦ f x i))
    (hg : ∀ i, Measurable (fun x ↦ g x i)) :
    Measurable (fun x ↦ crossoverPairedNormalColumns (f x) (g x)) := by
  apply Measurable.of_eval_matrix
  rintro (i|i) (j|j)
  · exact hf i
  · exact measurable_const
  · exact measurable_const
  · exact hg i

set_option maxHeartbeats 1200000 in
private theorem measurable_coeff_crossoverBorderedSourcePolynomial {Ω : Type*} [MeasurableSpace Ω]
    {D S : Ω→Matrix I I ℂ} {V : Ω→Matrix I N ℂ} {U : Ω→Matrix N I ℂ}
    (hD : Measurable D) (hS : Measurable S) (hV : Measurable V) (hU : Measurable U) (p : ℕ) :
    Measurable (fun v ↦ (crossoverBorderedSourcePolynomial (D v) (S v) (V v) (U v)).coeff p) := by
  let E := Matrix I I ℂ × Matrix I I ℂ × Matrix I N ℂ × Matrix N I ℂ
  have hCoeff : Continuous (fun w : E ↦
      (crossoverBorderedSourcePolynomial w.1 w.2.1 w.2.2.1 w.2.2.2).coeff p) :=
    continuous_coeff_crossoverBorderedSourcePolynomial continuous_fst
      (continuous_fst.comp continuous_snd) (continuous_fst.comp (continuous_snd.comp continuous_snd))
      (continuous_snd.comp (continuous_snd.comp continuous_snd)) p
  let F (w : E) := (crossoverBorderedSourcePolynomial w.1 w.2.1 w.2.2.1 w.2.2.2).coeff p
  let G (v : Ω) : E := (D v,S v,V v,U v)
  have hF : Measurable F := hCoeff.measurable
  have hG : Measurable G := hD.prodMk (hS.prodMk (hV.prodMk hU))
  change Measurable (F ∘ G)
  exact hF.comp hG

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 1800000 in
theorem measurable_coeff_crossoverRankOneFlatSourcePolynomial
    {Ω : Type*} [MeasurableSpace Ω]
    {x : Ω→(Fin l→ℝ)} {y : Ω→(J→ℝ)} {D : Ω→Matrix I I ℂ}
    (hx : Measurable x) (hy : Measurable y) (hD : Measurable D)
    (t d₀ : ℂ) (p : ℕ) :
    Measurable (fun v ↦ (crossoverRankOneFlatSourcePolynomial (x v) (y v) t d₀ (D v)).coeff p) := by
  let b (v : Ω) := Fin.snoc (α:=fun _ ↦ ℝ) (x v) (-∑ i,x v i)
  let F (v : Ω) := crossoverRankOnePhysicalMass (b v)
  let u (v : Ω) := crossoverRankOneAngularScalar (y v)
  let f (v : Ω) := crossoverRankOnePositiveNormal (F v)
  let g (v : Ω) := crossoverRankOneReciprocalNormal (F v)
  let V (v : Ω) := crossoverPairedNormalColumns (fun i ↦ (f v i:ℂ)) (fun i ↦ u v i*g v i)
  let U (v : Ω) := crossoverPairedNormalColumns (fun i ↦ u v i*f v i) (fun i ↦ (g v i:ℂ))
  let S (v : Ω) := crossoverRankOneGaugedCutStaircase (x v) (y v) t
  have hb : Measurable b := continuous_crossoverRankOneFreeArray.measurable.comp hx
  have hu (i : J) : Measurable (fun v ↦ u v i) :=
    (continuous_crossoverRankOneAngularScalar i).measurable.comp hy
  have hF (i : J) : Measurable (fun v ↦ F v i) :=
    (measurable_crossoverRankOnePhysicalMass i).comp hb
  have hf (i : J) : Measurable (fun v ↦ (f v i:ℂ)) := by
    unfold f crossoverRankOnePositiveNormal
    exact Complex.ofRealCLM.continuous.measurable.comp
      (Real.continuous_sqrt.measurable.comp ((hF i).div_const _))
  have hg (i : J) : Measurable (fun v ↦ (g v i:ℂ)) := by
    unfold g crossoverRankOneReciprocalNormal
    exact Complex.ofRealCLM.continuous.measurable.comp (Real.continuous_sqrt.measurable.comp
      ((hF i).inv.div (Finset.measurable_fun_sum _ fun j _ ↦ (hF j).inv)))
  let f₀ (v : Ω) (i : J) : ℂ := f v i
  let g₀ (v : Ω) (i : J) : ℂ := g v i
  let f₁ (v : Ω) (i : J) : ℂ := u v i*f₀ v i
  let g₁ (v : Ω) (i : J) : ℂ := u v i*g₀ v i
  have hf₁ (i : J) : Measurable (fun v : Ω ↦ f₁ v i) := (hu i).mul (hf i)
  have hg₁ (i : J) : Measurable (fun v : Ω ↦ g₁ v i) := (hu i).mul (hg i)
  have hV : Measurable V := measurable_crossoverPairedNormalColumns f₀ g₁ hf hg₁
  have hU : Measurable U := measurable_crossoverPairedNormalColumns f₁ g₀ hf₁ hg
  let G (v : Ω) : (Fin l→ℝ) × (J→ℝ) := (x v,y v)
  have hG : Measurable G := hx.prodMk hy
  have hS : Measurable S := by
    change Measurable ((fun v : (Fin l→ℝ) × (J→ℝ) ↦ crossoverRankOneGaugedCutStaircase v.1 v.2 t) ∘ G)
    exact (measurable_crossoverRankOneGaugedCutStaircase t).comp hG
  let H (v : Matrix I N ℂ) : Matrix N I ℂ := vᴴ
  have hH : Measurable H := continuous_id.matrix_conjTranspose.measurable
  have hU' : Measurable (H ∘ U) := hH.comp hU
  have hCoeff : Measurable (fun v ↦ (crossoverBorderedSourcePolynomial (D v) (S v) (V v) (U v)ᴴ).coeff p) :=
    measurable_coeff_crossoverBorderedSourcePolynomial hD hS hV hU' p
  let J₀ (v : Ω) := (crossoverRankOnePhysicalReciprocalJacobian (b v):ℂ)/d₀
  have hJ : Measurable J₀ :=
    (Complex.ofRealCLM.continuous.measurable.comp
      (continuous_crossoverRankOnePhysicalReciprocalJacobian.measurable.comp hb)).div_const _
  change Measurable (fun v ↦ (Polynomial.C (J₀ v)*
    crossoverBorderedSourcePolynomial (D v) (S v) (V v) (U v)ᴴ).coeff p)
  simp only [Polynomial.coeff_C_mul]
  exact hJ.mul hCoeff

end NHBandPoisson
