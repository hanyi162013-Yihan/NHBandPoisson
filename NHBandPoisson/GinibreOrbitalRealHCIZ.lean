module

public import NHBandPoisson.GinibreOrbitalConditionalAverage
public import NHBandPoisson.GinibreOrbitalCornerIntegral

/-! The real HCIZ formula follows by the principal-corner induction. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set

namespace NHBandPoisson

variable {n : ℕ}
local notation "I" => Fin n
local notation "S" => Fin (n+1)
local notation "J" => I ⊕ Fin 1
local notation "V" => (Fin n → ℝ)

theorem ginibreOrbitalRealIntegral_recursion (a x : S → ℝ) (ha : StrictMono a) :
    ginibreOrbitalRealIntegral a x = Real.exp (x (Fin.last n)*(∑ i, a i)) *
      ((n.factorial:ℝ) * ∫ b in ginibreInterlaceDomain a,
        ((Matrix.vandermonde b).det/(Matrix.vandermonde a).det) *
          ginibreOrbitalRealIntegral b (ginibreOrbitalShiftLast x)) := by
  let e : J ≃ S := finSumFinEquiv
  let C := Real.exp (x (Fin.last n)*(∑ i, a i))
  let f := ginibreOrbitalRealWeight (a ∘ e) (x ∘ e)
  let F (b : V) := ginibreOrbitalRealIntegral b (ginibreOrbitalShiftLast x)
  let p (u : ComplexUnitary J) := ginibreInterlaceRoots a ha (ginibreOrbitalCornerWeightChart u)
  change ginibreOrbitalRealIntegral a x=C*((n.factorial:ℝ) *
    ∫ b in ginibreInterlaceDomain a, ((Matrix.vandermonde b).det/(Matrix.vandermonde a).det)*F b)
  rw [ginibreOrbitalRealIntegral_reindex e]
  change (∫ u, f u ∂complexUnitaryHaar J)=_
  rw [integral_ginibreOrbitalRightAverage f (continuous_ginibreOrbitalRealWeight _ _)]
  have hEq : (fun u ↦ ∫ v, f (u*ginibreOrbitalBlockUnitary v) ∂complexUnitaryHaar I) =ᵐ[complexUnitaryHaar J]
      (fun u ↦ C*F (p u)) := by
    filter_upwards [ae_ginibreOrbitalCornerWeightChart_mem] with u hu
    obtain ⟨q,hq⟩ := ginibreOrbitalCorner_diagonalization a ha u hu
    exact integral_ginibreOrbitalRealWeight_corner a x u (p u) q hq
  rw [integral_congr_ae hEq,integral_const_mul]
  have hF : Measurable F := measurable_ginibreOrbitalRealIntegral _
  exact congrArg (C*·) (integral_ginibreOrbitalCornerRoots a ha hF
    (fun b ↦ ginibreOrbitalRealIntegral_nonneg b _))

theorem ginibreOrbitalRealIntegral_eq_det (n : ℕ) (a x : Fin n → ℝ)
    (ha : StrictMono a) (hx : StrictMono x) :
    ginibreOrbitalRealIntegral a x =
      (∏ j : Fin n, (j.val.factorial:ℝ)) *
        ((ginibreOrbitalExpMatrix a x).det/((Matrix.vandermonde a).det*(Matrix.vandermonde x).det)) := by
  induction n with
  | zero =>
    have h (u : ComplexUnitary (Fin 0)) : ginibreOrbitalRealWeight a x u=1 := by
      simp [ginibreOrbitalRealWeight,ginibrePairedOrbitalExponent,Matrix.trace]
    simp [ginibreOrbitalRealIntegral,h,Matrix.det_fin_zero]
  | succ n ih =>
    let y := ginibreOrbitalShiftLast x
    let A := (Matrix.vandermonde a).det
    let Y := (Matrix.vandermonde y).det
    let H := ∏ j : Fin n, (j.val.factorial:ℝ)
    let G := ∏ i : Fin n, (x (Fin.last n)-x i.castSucc)
    have hy : StrictMono y := fun i j hij ↦
      sub_lt_sub_right (hx (Fin.castSucc_lt_castSucc_iff.mpr hij)) _
    have hA : 0<A := ginibreVandermonde_det_pos a ha
    have hY : 0<Y := ginibreVandermonde_det_pos y hy
    have hG : 0<G := Finset.prod_pos fun i _ ↦ sub_pos.mpr (hx i.isLt)
    have hX : (Matrix.vandermonde x).det = Y*G := by
      rw [ginibreVandermonde_det_castSucc]
      have hY' : Y=(Matrix.vandermonde (fun i : Fin n ↦ x i.castSucc)).det :=
        Matrix.det_vandermonde_sub _ _
      rw [hY']
    have hInt : (∫ b in ginibreInterlaceDomain a,
        ((Matrix.vandermonde b).det/A)*ginibreOrbitalRealIntegral b y) =
          (H/(A*Y)) * ∫ b in ginibreInterlaceDomain a, (ginibreOrbitalExpMatrix b y).det := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun (isOpen_ginibreInterlaceDomain a).measurableSet
      intro b hb
      have hB : StrictMono b := GinibreStrictInterlace.strictMono hb ha.monotone
      have hBV := ginibreVandermonde_det_pos b hB
      dsimp only
      rw [ih b y hB hy]
      change ((Matrix.vandermonde b).det/A)*(H*((ginibreOrbitalExpMatrix b y).det/
        ((Matrix.vandermonde b).det*Y))) = _
      field_simp [hA.ne',hY.ne',hBV.ne']
    rw [ginibreOrbitalRealIntegral_recursion a x ha,hInt,Fin.prod_univ_castSucc,
      det_ginibreOrbitalExpMatrix_recursion a x ha.monotone hx,hX]
    change _ = (H*(n.factorial:ℝ))*(_/(A*(Y*G)))
    field_simp [hA.ne',hY.ne',hG.ne']
    ring

end NHBandPoisson
