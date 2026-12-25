module

public import NHBandPoisson.OpenPathEndpointSlopeTaylor
public import NHBandPoisson.OpenPathCompensatedRemainderLipschitz
public import NHBandPoisson.PathEnergyDirectionalSum

/-! The remaining derivative after subtracting the exact quadratic
energy contains only local cubic errors and two quadratic boundary terms. -/

@[expose] public noncomputable section

open Set
open scoped Matrix BigOperators

namespace NHBandPoisson

theorem hasDerivAt_openPathFlatQuadratic_uniformShift {n : ℕ} (q : ℝ) (y : Fin (n + 1) → ℝ) (t : ℝ) :
    let Y (u : ℝ) (i : Fin (n + 1)) := y i + u
    HasDerivAt (fun u ↦ (Y u ⬝ᵥ (openPathFlatPrecision q n *ᵥ Y u)) / 2)
      ((2 * (1 - q) / 3) * (∑ i, Y t i) +
        ((4 * q - 1) / 12) * (Y t 0 + Y t (Fin.last n))) t := by
  intro Y
  let a := 2 * (1 - q) / 3
  let b := (2 * q - 1) / 9
  let c := (4 * q - 1) / 12
  let P := ∑ i : Fin n, ((openIncrementDifferenceMatrix n *ᵥ y) i) ^ 2
  have hDiff (u : ℝ) (i : Fin n) :
      (openIncrementDifferenceMatrix n *ᵥ Y u) i = (openIncrementDifferenceMatrix n *ᵥ y) i := by
    rw [openIncrementDifferenceMatrix_mulVec, openIncrementDifferenceMatrix_mulVec]
    unfold Y
    ring
  have he (u : ℝ) : (Y u ⬝ᵥ (openPathFlatPrecision q n *ᵥ Y u)) / 2 =
      (a * (∑ i, Y u i ^ 2) + b * P + c * ((Y u 0) ^ 2 + (Y u (Fin.last n)) ^ 2)) / 2 := by
    rw [openPathFlatPrecision_dotProduct, quadraticOpenBulkPrecision_dotProduct]
    simp only [hDiff]
    rfl
  have hSq (i : Fin (n + 1)) : HasDerivAt (fun u ↦ Y u i ^ 2) (2 * Y t i) t := by
    have h := (((hasDerivAt_id t).const_add (y i)).pow 2)
    have he : (fun u ↦ Y u i ^ 2) = (fun u ↦ y i + id u) ^ 2 := by
      funext u
      rfl
    rw [he]
    simpa only [id_eq, show (2 : ℕ) - 1 = 1 by decide, pow_one, Nat.cast_ofNat, mul_one, Y] using h
  have hSum : HasDerivAt (fun u ↦ ∑ i, Y u i ^ 2) (2 * ∑ i, Y t i) t := by
    rw [Finset.mul_sum]
    exact HasDerivAt.fun_sum (fun i _ ↦ hSq i)
  have h := (((hSum.const_mul a).add_const (b * P)).fun_add
    (((hSq 0).fun_add (hSq (Fin.last n))).const_mul c)).div_const 2
  simp_rw [he]
  convert h using 1
  change a * (∑ i, Y t i) + c * (Y t 0 + Y t (Fin.last n)) =
    (a * (2 * ∑ i, Y t i) + c * (2 * Y t 0 + 2 * Y t (Fin.last n))) / 2
  ring

theorem exists_openPathCompensatedRemainder_uniformSlope_twoFifths :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} (y : Fin (n + 1) → ℝ) (t : ℝ),
      (∀ i, |y i + t| ≤ 1) →
      ∃ d, HasDerivAt (fun s ↦ openPathCompensatedRemainder (2 / 5) (2 / 5) (fun i ↦ y i + s)) d t ∧
        |d| ≤ C * ((y 0 + t) ^ 2 + (y (Fin.last n) + t) ^ 2 + ∑ i, |y i + t| ^ 3) := by
  let q : ℝ := 2 / 5
  obtain ⟨B, hB, hEnd⟩ := exists_openPathEndpointSlope_taylor q
  let K := pathTaylorConstant 1
  let c := (1 + q) / 18
  let C := B + |c| + 8 * K
  have hK : 0 ≤ K := pathTaylorConstant_nonneg _
  have hC : 0 < C := by unfold C; positivity [abs_nonneg c]
  refine ⟨C, hC, ?_⟩
  intro n y t hy
  let Y (s : ℝ) (i : Fin (n + 1)) := y i + s
  let v := Y t
  let e : Fin (n + 2) → ℝ := fun _ ↦ q
  let a := (1 - q) / 3
  let d := (∑ i, openPathEdgeScore e v i) -
    ((2 * a) * (∑ i, v i) + ((4 * q - 1) / 12) * (v 0 + v (Fin.last n)))
  have hU : HasDerivAt (fun s ↦ openPathPotential e (Y s)) (∑ i, openPathEdgeScore e v i) t := by
    simpa only [Y, v, mul_one, one_mul] using hasDerivAt_openPathPotential e y (fun _ ↦ 1) t
  have hQ := hasDerivAt_openPathFlatQuadratic_uniformShift q y t
  have hRem : HasDerivAt (fun s ↦ openPathCompensatedRemainder q q (Y s)) d t := by
    have h := (hU.sub_const (openPathPotential e 0)).fun_sub hQ
    have hEq (s : ℝ) : openPathCompensatedRemainder q q (Y s) =
        (openPathPotential e (Y s) - openPathPotential e 0) -
          (Y s ⬝ᵥ (openPathFlatPrecision q n *ᵥ Y s)) / 2 := by
      unfold openPathCompensatedRemainder
      rw [openPathCompensatedEnergy_twoFifths_eq]
    simp_rw [hEq]
    convert h using 1
    unfold d a v
    ring
  refine ⟨d, hRem, ?_⟩
  let E (j : Fin n) := pathInteriorDirectionalDerivative q (v j.castSucc) (v j.succ) -
    (a * (v j.castSucc + v j.succ) + c * ((v j.succ) ^ 2 - (v j.castSucc) ^ 2))
  let L := openPathEndpointSlope q (v 0) - (2 - 3 * q) / 4 - v 0 / 4
  let R := openPathEndpointSlope q (-v (Fin.last n)) - (2 - 3 * q) / 4 - (-v (Fin.last n)) / 4
  have hE : |∑ j, E j| ≤ 8 * K * ∑ i, |v i| ^ 3 := by
    have hLoc (j : Fin n) : |E j| ≤ K * (|v j.castSucc| + |v j.succ|) ^ 3 :=
      pathInteriorDirectionalDerivative_quadratic_on_cube q (v j.castSucc) (v j.succ) 1
        (by norm_num [q]) (by norm_num [q]) (hy _) (hy _)
    refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun j _ ↦ hLoc j).trans ?_)
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (sum_path_pair_cube_le v) hK).trans_eq (by ring)
  have hL : |L| ≤ B * (v 0) ^ 2 := hEnd (v 0) (hy _)
  have hR : |R| ≤ B * (v (Fin.last n)) ^ 2 := by
    simpa only [neg_sq] using hEnd (-v (Fin.last n)) (by simpa only [abs_neg] using hy (Fin.last n))
  have hD : d = L - R + c * ((v (Fin.last n)) ^ 2 - (v 0) ^ 2) + ∑ j, E j := by
    unfold d
    rw [sum_openPathEdgeScore_eq_interior e q v (fun _ _ ↦ rfl)]
    have h₀ : openPathVertexRatio v 0 = 1 + Real.exp (v 0) := by
      unfold openPathVertexRatio
      have hL : openPathVertexLeft v 0 = 0 := by simp [openPathVertexLeft]
      rw [hL, add_zero]
      conv_lhs => rw [← Fin.castSucc_zero, openPathVertexRight_castSucc]
    have h₁ : openPathVertexRatio v (Fin.last (n + 1)) = 1 + Real.exp (-v (Fin.last n)) :=
      openPathVertexRatio_end v
    rw [h₀, h₁]
    unfold E
    rw [Finset.sum_sub_distrib, sum_path_pairTaylor]
    unfold L R a e openPathEndpointSlope
    ring
  have hBnd : |c * ((v (Fin.last n)) ^ 2 - (v 0) ^ 2)| ≤
      |c| * ((v 0) ^ 2 + (v (Fin.last n)) ^ 2) := by
    rw [abs_mul]
    have h := abs_sub ((v (Fin.last n)) ^ 2) ((v 0) ^ 2)
    rw [abs_of_nonneg (sq_nonneg (v (Fin.last n))), abs_of_nonneg (sq_nonneg (v 0)),
      add_comm ((v (Fin.last n)) ^ 2) ((v 0) ^ 2)] at h
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  rw [hD]
  refine ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add hL hR)) hBnd)) hE)).trans ?_
  have hCB : B + |c| ≤ C := le_add_of_nonneg_right (by positivity)
  have hCK : 8 * K ≤ C := le_add_of_nonneg_left (by positivity)
  change B * (v 0) ^ 2 + B * (v (Fin.last n)) ^ 2 + |c| * ((v 0) ^ 2 + (v (Fin.last n)) ^ 2) +
    8 * K * ∑ i, |v i| ^ 3 ≤ C * ((v 0) ^ 2 + (v (Fin.last n)) ^ 2 + ∑ i, |v i| ^ 3)
  calc
    _ = (B + |c|) * ((v 0) ^ 2 + (v (Fin.last n)) ^ 2) + 8 * K * ∑ i, |v i| ^ 3 := by ring
    _ ≤ C * ((v 0) ^ 2 + (v (Fin.last n)) ^ 2) + C * ∑ i, |v i| ^ 3 :=
      add_le_add (mul_le_mul_of_nonneg_right hCB (by positivity)) (mul_le_mul_of_nonneg_right hCK (by positivity))
    _ = _ := by ring

theorem exists_openPathCompensatedRemainder_uniformShift_twoFifths :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} (y : Fin (n + 1) → ℝ) (s t D : ℝ),
      0 ≤ D → D ≤ 1 → (∀ u ∈ Icc (min s t) (max s t), ∀ i, |y i + u| ≤ D) →
      |openPathCompensatedRemainder (2 / 5) (2 / 5) (fun i ↦ y i + t) -
        openPathCompensatedRemainder (2 / 5) (2 / 5) (fun i ↦ y i + s)| ≤
        C * (2 * D ^ 2 + ((n + 1 : ℕ) : ℝ) * D ^ 3) * |t - s| := by
  obtain ⟨C, hC, hSlope⟩ := exists_openPathCompensatedRemainder_uniformSlope_twoFifths
  refine ⟨C, hC, ?_⟩
  intro n y s t D hD hD₁ hCube
  let f (u : ℝ) := openPathCompensatedRemainder (2 / 5) (2 / 5) (fun i ↦ y i + u)
  have hDeriv (u : ℝ) (hu : u ∈ Icc (min s t) (max s t)) :
      ∃ d, HasDerivAt f d u ∧ |d| ≤ C * (2 * D ^ 2 + ((n + 1 : ℕ) : ℝ) * D ^ 3) := by
    obtain ⟨d, hd, hBd⟩ := hSlope y u (fun i ↦ (hCube u hu i).trans hD₁)
    have hsq (i : Fin (n + 1)) : (y i + u) ^ 2 ≤ D ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hCube u hu i) 2
    have hCub : (∑ i, |y i + u| ^ 3) ≤ ((n + 1 : ℕ) : ℝ) * D ^ 3 := by
      have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦
        pow_le_pow_left₀ (abs_nonneg _) (hCube u hu i) 3)
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h
    exact ⟨d, hd, hBd.trans (mul_le_mul_of_nonneg_left
      (add_le_add ((add_le_add (hsq 0) (hsq (Fin.last n))).trans_eq (by ring)) hCub) hC.le)⟩
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun u hu ↦ ((hDeriv u hu).choose_spec.1).differentiableAt)
    (fun u hu ↦ by rw [(hDeriv u hu).choose_spec.1.deriv, Real.norm_eq_abs]; exact (hDeriv u hu).choose_spec.2)
    (convex_Icc _ _) (show s ∈ Icc (min s t) (max s t) from ⟨min_le_left _ _, le_max_left _ _⟩)
    (show t ∈ Icc (min s t) (max s t) from ⟨min_le_right _ _, le_max_right _ _⟩)
  simpa only [Real.norm_eq_abs] using h

end NHBandPoisson
