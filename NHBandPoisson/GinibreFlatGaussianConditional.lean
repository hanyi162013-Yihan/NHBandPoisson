module

public import NHBandPoisson.GinibreFlatGaussianFourier
public import NHBandPoisson.GinibreGaussianPolynomialConstant

/-! The Gaussian expectation over nonconstant site modes keeps only the constant mode. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped NNReal

namespace NHBandPoisson

variable {l k : ℕ}
local notation "F" => Fin k
local notation "J" => Fin (l+1)
local notation "K" => Fin l × (F × F)
local notation "M" => Matrix F F ℂ
local notation "A" => Matrix (F × F) J ℂ

def ginibreAssembleSiteModes (x : M) (z : K → ℂ) : A :=
  Matrix.of fun p j ↦ Fin.cases (x p.1 p.2) (fun i ↦ z (i,p)) j

def ginibreFlatSiteMatrix {R : Type*} (g : Matrix (F × F) J R) (i : J) : Matrix F F R :=
  Matrix.of fun a b ↦ g (a,b) i

theorem integral_ginibreFlatGaussianConditional (x : M) (n : ℕ) (σ : ℝ≥0) :
    (∫ z : K → ℂ, ∏ i : J,
       (ginibreFlatSiteMatrix (ginibreFlatFourierRotate l (ginibreAssembleSiteModes x z)) i).det^n
      ∂Measure.pi (fun _ ↦ circularGaussian σ)) =
      (((((Real.sqrt ((l+1:ℕ):ℝ))⁻¹:ℝ):ℂ) • x).det)^(n*(l+1)) := by
  let R := MvPolynomial K ℂ
  let U := (ginibreUnitaryCycleFourier l).valᴴ
  let G : Matrix (F × F) J R :=
    Matrix.of fun p j ↦ Fin.cases (MvPolynomial.C (x p.1 p.2)) (fun i ↦ MvPolynomial.X (i,p)) j
  let p : R := ∏ i : J, (ginibreFlatSiteMatrix (G*(U.map MvPolynomial.C)) i).det^n
  have hVal (z : K → ℂ) : MvPolynomial.eval z p = ∏ i : J,
      (ginibreFlatSiteMatrix (ginibreFlatFourierRotate l (ginibreAssembleSiteModes x z)) i).det^n := by
    let ev := MvPolynomial.eval z
    have hG : G.map ev=ginibreAssembleSiteModes x z := by
      ext q j
      refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp [G,ev,ginibreAssembleSiteModes]
    have hU : (U.map MvPolynomial.C).map ev=U := by
      ext a b
      simp [ev]
    have hSite (i : J) : (ginibreFlatSiteMatrix (G*(U.map MvPolynomial.C)) i).map ev =
        ginibreFlatSiteMatrix (ginibreFlatFourierRotate l (ginibreAssembleSiteModes x z)) i := by
      have h : (G*(U.map MvPolynomial.C)).map ev =
          ginibreAssembleSiteModes x z*U := by
        rw [Matrix.map_mul,hG,hU]
      ext a b
      exact congrFun (congrFun h (a,b)) i
    change ev p=_
    simp only [p,map_prod,map_pow,RingHom.map_det,RingHom.mapMatrix_apply,hSite]
  simp_rw [← hVal]
  rw [integral_ginibreGaussianPolynomial_eq_constant,hVal]
  have hZero : ginibreAssembleSiteModes (l:=l) x (fun _ ↦ 0) =
      Matrix.of (fun (p : F × F) j ↦ if j=0 then x p.1 p.2 else 0) := by
    ext q j
    refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp [ginibreAssembleSiteModes]
  have hConst (i : J) :
      ginibreFlatSiteMatrix (ginibreFlatFourierRotate l (ginibreAssembleSiteModes x (fun _ ↦ 0))) i =
        ((((Real.sqrt ((l+1:ℕ):ℝ))⁻¹:ℝ):ℂ) • x) := by
    rw [hZero]
    ext a b
    exact ginibreFlatFourierRotate_constantInput l (fun p : F × F ↦ x p.1 p.2) (a,b) i
  simp only [hConst,Finset.prod_const,Finset.card_univ,Fintype.card_fin,pow_mul]

end NHBandPoisson
