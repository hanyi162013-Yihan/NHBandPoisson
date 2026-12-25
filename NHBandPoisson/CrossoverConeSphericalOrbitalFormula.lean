module

public import NHBandPoisson.CrossoverConeSphericalOrbitalRecursion
public import NHBandPoisson.CrossoverConeSphericalDeterminant

/-! The Haar average of the principal powers is a power alternant
divided by the two Vandermonde determinants. -/

@[expose] public noncomputable section

open Function Matrix MeasureTheory Set
open scoped ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "V[" k "]" => Fin k → ℝ

def crossoverConePrincipalPowerExponents {k : ℕ} (x : V[k]) : V[k] :=
  fun i ↦ x i+(i.val:ℝ)-((k:ℝ)-1)

set_option maxHeartbeats 2300000 in
theorem crossoverConePrincipalOrbitalIntegral_eq_det (k : ℕ) (a x : V[k])
    (ha : StrictMono a) (ha₀ : ∀ i, 0<a i) (hx : StrictMono x) :
    crossoverConePrincipalOrbitalIntegral a (crossoverConePrincipalPowerExponents x) =
      (∏ j : Fin k, (j.val.factorial:ℝ)) *
        ((ginibreOrbitalExpMatrix (Real.log ∘ a) x).det /
          ((Matrix.vandermonde a).det*(Matrix.vandermonde x).det)) := by
  induction k with
  | zero =>
    simp [crossoverConePrincipalOrbitalIntegral,crossoverConePrincipalPower,Matrix.det_fin_zero]
  | succ n ih =>
    let t := x (Fin.last n)
    let y (i : Fin n) := x i.castSucc-t-1
    let s := crossoverConePrincipalPowerExponents x
    let A := (Matrix.vandermonde a).det
    let Y := (Matrix.vandermonde y).det
    let H := ∏ j : Fin n, (j.val.factorial:ℝ)
    let G := ∏ i : Fin n, (t-x i.castSucc)
    have hs : s (Fin.last n)=t := by unfold s t crossoverConePrincipalPowerExponents; simp
    have hShift : (fun i : Fin n ↦ s i.castSucc-s (Fin.last n)) = crossoverConePrincipalPowerExponents y := by
      rw [hs]
      funext i
      unfold s y crossoverConePrincipalPowerExponents
      rw [Fin.val_castSucc]
      push_cast
      ring
    have hy : StrictMono y := fun i j hij ↦ sub_lt_sub_right
      (sub_lt_sub_right (hx (Fin.castSucc_lt_castSucc_iff.mpr hij)) _) _
    have hA : 0 < A := ginibreVandermonde_det_pos a ha
    have hY : 0 < Y := ginibreVandermonde_det_pos y hy
    have hG : 0 < G := Finset.prod_pos fun i _ ↦ sub_pos.mpr (hx i.isLt)
    have hX : (Matrix.vandermonde x).det = Y*G := by
      rw [ginibreVandermonde_det_castSucc]
      have hYE : (fun i : Fin n ↦ x i.castSucc) = fun i ↦ y i+(t+1) := by
        funext i
        unfold y
        ring
      conv_lhs => rw [hYE,Matrix.det_vandermonde_add]
    have hInt : (∫ b in ginibreInterlaceDomain a,
        ((Matrix.vandermonde b).det/A)*crossoverConePrincipalOrbitalIntegral b (crossoverConePrincipalPowerExponents y)) =
        (H/(A*Y)) * ∫ b in ginibreInterlaceDomain a, (ginibreOrbitalExpMatrix (Real.log ∘ b) y).det := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun (isOpen_ginibreInterlaceDomain a).measurableSet
      intro b hb
      have hB : StrictMono b := GinibreStrictInterlace.strictMono hb ha.monotone
      have hB₀ (i : Fin n) : 0 < b i := (ha₀ i.castSucc).trans (hb i).1
      have hBV := ginibreVandermonde_det_pos b hB
      change ((Matrix.vandermonde b).det/A)*
        crossoverConePrincipalOrbitalIntegral b (crossoverConePrincipalPowerExponents y) = _
      rw [ih b y hB hB₀ hy]
      change ((Matrix.vandermonde b).det/A)*(H*((ginibreOrbitalExpMatrix (Real.log ∘ b) y).det/
        ((Matrix.vandermonde b).det*Y))) = _
      field_simp [hA.ne',hY.ne',hBV.ne']
    change crossoverConePrincipalOrbitalIntegral a s = _
    rw [crossoverConePrincipalOrbitalIntegral_recursion a s ha ha₀,hShift,hs,hInt,
      Fin.prod_univ_castSucc,det_crossoverConePowerAlternant_recursion a x ha.monotone ha₀ hx,hX]
    let I := ∫ b in ginibreInterlaceDomain a, (ginibreOrbitalExpMatrix (Real.log ∘ b) y).det
    let C := Real.exp (t*∑ i, Real.log (a i))
    change C*((n.factorial:ℝ)*(H/(A*Y)*I)) =
      (H*(n.factorial:ℝ))*((C*(I*G))/(A*(Y*G)))
    field_simp [hA.ne',hY.ne',hG.ne']

end NHBandPoisson
