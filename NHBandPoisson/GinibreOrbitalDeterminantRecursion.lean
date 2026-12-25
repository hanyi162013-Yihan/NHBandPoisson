module

public import NHBandPoisson.GinibreOrbitalAdjacentRows

/-! Integrating the shifted orbital determinant recovers the determinant in the next size. -/

@[expose] public noncomputable section

open Matrix MeasureTheory

namespace NHBandPoisson

variable {n : ℕ}
local notation "I" => Fin (n+1)
local notation "V" => (Fin n → ℝ)

def ginibreOrbitalShiftLast (x : I → ℝ) : V :=
  fun j ↦ x j.castSucc-x (Fin.last n)

theorem det_ginibreOrbitalExpMatrix_recursion (a x : I → ℝ)
    (ha : Monotone a) (hx : StrictMono x) :
    (ginibreOrbitalExpMatrix a x).det =
      Real.exp (x (Fin.last n)*(∑ i, a i)) *
        ((∫ b in ginibreInterlaceDomain a, (ginibreOrbitalExpMatrix b (ginibreOrbitalShiftLast x)).det) *
          ∏ i : Fin n, (x (Fin.last n)-x i.castSucc)) := by
  let x₀ := x (Fin.last n)
  let y (j : I) := x j-x₀
  let A := ginibreOrbitalExpMatrix a x
  let B := ginibreOrbitalExpMatrix a y
  let E : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
    (Real.exp (y j.castSucc*a i.succ)-Real.exp (y j.castSucc*a i.castSucc))/y j.castSucc
  let g (i : Fin n) := x₀-x i.castSucc
  have hA : A=Matrix.diagonal (fun i ↦ Real.exp (x₀*a i))*B := by
    ext i j
    rw [Matrix.diagonal_mul]
    change Real.exp (x j*a i)=Real.exp (x₀*a i)*Real.exp ((x j-x₀)*a i)
    rw [← Real.exp_add]
    congr 1
    ring
  have hb (i : I) : B i (Fin.last n)=1 := by
    simp [B,ginibreOrbitalExpMatrix,y,x₀]
  have hB : B.det=(E*Matrix.diagonal g).det := by
    rw [det_ginibreAdjacentRows B hb]
    congr 1
    ext i j
    rw [Matrix.mul_diagonal]
    have hg : g j ≠ 0 := (sub_pos.mpr (hx j.isLt)).ne'
    have hy : y j.castSucc = -g j := by unfold y g; ring
    change Real.exp (y j.castSucc*a i.castSucc)-Real.exp (y j.castSucc*a i.succ)=
      ((Real.exp (y j.castSucc*a i.succ)-Real.exp (y j.castSucc*a i.castSucc))/y j.castSucc)*g j
    rw [hy,div_neg,← neg_div,div_mul_cancel₀ _ hg]
    ring
  have hE :
      (∫ b in ginibreInterlaceDomain a, (ginibreOrbitalExpMatrix b (ginibreOrbitalShiftLast x)).det)=E.det :=
    integral_ginibreOrbitalExpMatrix_interlace a ha _ (fun j ↦ sub_ne_zero.mpr (hx j.isLt).ne)
  change A.det=_
  rw [hA,Matrix.det_mul,Matrix.det_diagonal,← Real.exp_sum,← Finset.mul_sum,
    hB,Matrix.det_mul,Matrix.det_diagonal,hE]

end NHBandPoisson
