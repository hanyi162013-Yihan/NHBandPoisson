module

public import NHBandPoisson.OpenPathCompensatedTaylorScale
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Uniform cubic remainder for the exact open energy, including both
endpoint terms. -/

@[expose] public noncomputable section

open Set Filter
open scoped BigOperators Matrix Topology

namespace NHBandPoisson

private theorem iteratedDeriv_line_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} (hF : ContDiff ℝ 3 F) (a v : E) (t : ℝ) :
    ‖iteratedDeriv 3 (fun s : ℝ ↦ F (a + s • v)) t‖ ≤
      ‖iteratedFDeriv ℝ 3 F (a + t • v)‖ * ‖v‖ ^ 3 := by
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hG : ContDiff ℝ 3 (fun x : E ↦ F (a + x)) :=
    hF.comp (contDiff_const.add contDiff_id)
  change ‖iteratedDeriv 3 ((fun x : E ↦ F (a + x)) ∘ L) t‖ ≤ _
  rw [iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_right hG t (by norm_num),
    iteratedFDeriv_comp_add_left]
  change ‖iteratedFDeriv ℝ 3 F (a + t • v) (fun _ : Fin 3 ↦ (1 : ℝ) • v)‖ ≤ _
  simp only [one_smul]
  exact (iteratedFDeriv ℝ 3 F (a + t • v)).le_opNorm_mul_pow_of_le (by simp)

def openLocalRatioEnergy (b : ℝ) (x : ℝ × ℝ × ℝ) : ℝ :=
  ratioEnergy x.1 (1 + Real.exp x.2.1 + b * Real.exp x.2.2)

theorem contDiff_openLocalRatioEnergy (b : ℝ) (hb : 0 ≤ b) :
    ContDiff ℝ 3 (openLocalRatioEnergy b) := by
  let D (x : ℝ × ℝ × ℝ) := 1 + Real.exp x.2.1 + b * Real.exp x.2.2
  have hD : ContDiff ℝ 3 D := by unfold D; fun_prop
  have hD₀ (x : ℝ × ℝ × ℝ) : D x ≠ 0 := by unfold D; positivity
  have hlog := (hD.div_const 3).log (fun x ↦ div_ne_zero (hD₀ x) (by norm_num))
  have hRatio : ContDiff ℝ 3 (fun x ↦ 3 / D x - 1) :=
    (contDiff_const.div hD hD₀).sub contDiff_const
  exact hlog.add (contDiff_fst.mul hRatio)

private theorem exists_openLocalRatioEnergy_deriv_bound (b : ℝ) (hb : 0 ≤ b) :
    ∃ C > (0 : ℝ), ∀ q u v r t : ℝ, q ∈ Icc 0 1 → 0 ≤ r → r ≤ 1 →
      |u| ≤ r → |v| ≤ r → t ∈ Icc 0 1 →
      ‖iteratedDeriv 3 (fun s ↦ openLocalRatioEnergy b (q, s * u, s * v)) t‖ ≤ C * r ^ 3 := by
  let K : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ (Icc (-1) 1 ×ˢ Icc (-1) 1)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hF := contDiff_openLocalRatioEnergy b hb
  have hC : Continuous (fun x ↦ ‖iteratedFDeriv ℝ 3 (openLocalRatioEnergy b) x‖) :=
    (hF.continuous_iteratedFDeriv (by norm_num)).norm
  obtain ⟨D, hD⟩ := hK.bddAbove_image hC.continuousOn
  refine ⟨max 1 D, (by positivity), ?_⟩
  intro q u v r t hq hr hr' hu hv ht
  have ht' (z : ℝ) (hz : |z| ≤ r) : t * z ∈ Icc (-1) 1 := by
    apply abs_le.mp
    rw [abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_mul ht.2 hz (abs_nonneg _) zero_le_one).trans (by simpa only [one_mul] using hr')
  have hP : (q, t * u, t * v) ∈ K := ⟨hq, ht' u hu, ht' v hv⟩
  have hB : ‖iteratedFDeriv ℝ 3 (openLocalRatioEnergy b) (q, t * u, t * v)‖ ≤ max 1 D :=
    (hD (mem_image_of_mem _ hP)).trans (le_max_right _ _)
  have hV : ‖((0, u, v) : ℝ × ℝ × ℝ)‖ ≤ r := by
    simpa only [Prod.norm_def, Real.norm_eq_abs, abs_zero, max_le_iff] using
      (show (0 : ℝ) ≤ r ∧ |u| ≤ r ∧ |v| ≤ r from ⟨hr, hu, hv⟩)
  have hEq (s : ℝ) : ((q, 0, 0) : ℝ × ℝ × ℝ) + s • ((0, u, v) : ℝ × ℝ × ℝ) =
      (q, s * u, s * v) := by simp [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  have h := iteratedDeriv_line_le hF (q, 0, 0) (0, u, v) t
  simp only [hEq] at h
  exact h.trans (mul_le_mul hB (pow_le_pow_left₀ (norm_nonneg _) hV 3) (pow_nonneg (norm_nonneg _) _) (by positivity))

theorem openPathEndpointEnergy_eq_openLocalRatioEnergy (q u : ℝ) :
    openPathEndpointEnergy q u = fun t ↦ openLocalRatioEnergy 0 (q, t * u, 0) := by
  funext t
  simp [openPathEndpointEnergy, openLocalRatioEnergy]

theorem openPathInteriorEnergy_eq_openLocalRatioEnergy (q u v : ℝ) :
    openPathInteriorEnergy q u v = fun t ↦ openLocalRatioEnergy 1 (q, t * (-u), t * v) := by
  funext t
  simp [openPathInteriorEnergy, localEnergy, neighborhoodRatio, openLocalRatioEnergy]

private theorem contDiff_openPathEndpointEnergy_three (q u : ℝ) :
    ContDiff ℝ 3 (openPathEndpointEnergy q u) := by
  rw [openPathEndpointEnergy_eq_openLocalRatioEnergy]
  exact (contDiff_openLocalRatioEnergy 0 le_rfl).comp (by fun_prop)

private theorem contDiff_openPathInteriorEnergy_three (q u v : ℝ) :
    ContDiff ℝ 3 (openPathInteriorEnergy q u v) := by
  rw [openPathInteriorEnergy_eq_openLocalRatioEnergy]
  exact (contDiff_openLocalRatioEnergy 1 zero_le_one).comp (by fun_prop)

theorem exists_openPathCompensatedEnergy_cubic_error_sumCubes :
    ∃ C > (0 : ℝ), ∀ (q r R : ℝ), q ∈ Icc 0 1 → r ∈ Icc 0 1 → 0 ≤ R → R ≤ 1 →
      ∀ {n : ℕ} (y : Fin (n + 1) → ℝ), (∀ i, |y i| ≤ R) →
        |openPathCompensatedEnergy q r y - (y ⬝ᵥ (openPathFlatPrecision q n *ᵥ y)) / 2| ≤
          C * ∑ i, |y i| ^ 3 := by
  obtain ⟨A, hA, hA'⟩ := exists_openLocalRatioEnergy_deriv_bound 0 le_rfl
  obtain ⟨B, hB, hB'⟩ := exists_openLocalRatioEnergy_deriv_bound 1 zero_le_one
  let C := max A B
  have hC : 0 < C := hA.trans_le (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro q r R hq hr _hR hR' n y hy
  let L := openPathEndpointEnergy q (y 0)
  let E := openPathEndpointEnergy r (-y (Fin.last n))
  let I (j : Fin n) := openPathInteriorEnergy q (y j.castSucc) (y j.succ)
  let U (t : ℝ) := ∑ j, I j t
  let F := openPathFlatLineEnergy q r y
  have hL : ContDiff ℝ 3 L := contDiff_openPathEndpointEnergy_three _ _
  have hE : ContDiff ℝ 3 E := contDiff_openPathEndpointEnergy_three _ _
  have hI (j : Fin n) : ContDiff ℝ 3 (I j) := contDiff_openPathInteriorEnergy_three _ _ _
  have hU : ContDiff ℝ 3 U := ContDiff.sum fun j _ ↦ hI j
  have hEq : F = fun t ↦ L t + (U t + E t) := funext (openPathFlatLineEnergy_eq q r y)
  have hF : ContDiff ℝ 3 F := hEq ▸ hL.add (hU.add hE)
  let X := ∑ i, |y i| ^ 3
  have hCube (u v : ℝ) : (max |u| |v|) ^ 3 ≤ |u| ^ 3 + |v| ^ 3 := by
    rcases le_total |u| |v| with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (pow_nonneg (abs_nonneg u) 3)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (pow_nonneg (abs_nonneg v) 3)
  have hBounds (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖iteratedDeriv 3 F t‖ ≤ 2 * C * X := by
    have hEndpoint (p u : ℝ) (hp : p ∈ Icc 0 1) (hu : |u| ≤ R) :
        ‖iteratedDeriv 3 (openPathEndpointEnergy p u) t‖ ≤ C * |u| ^ 3 := by
      rw [openPathEndpointEnergy_eq_openLocalRatioEnergy]
      have h := hA' p u 0 |u| t hp (abs_nonneg _) (hu.trans hR') le_rfl
        (by simpa only [abs_zero] using abs_nonneg u) ht
      simp only [mul_zero] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (abs_nonneg _) _))
    have hLeft : ‖iteratedDeriv 3 L t‖ ≤ C * |y 0| ^ 3 := hEndpoint q (y 0) hq (hy 0)
    have hRight : ‖iteratedDeriv 3 E t‖ ≤ C * |y (Fin.last n)| ^ 3 := by
      simpa only [E, abs_neg] using hEndpoint r (-y (Fin.last n)) hr (by simpa only [abs_neg] using hy _)
    let S (j : Fin n) := |y j.castSucc| ^ 3 + |y j.succ| ^ 3
    have hLoc (j : Fin n) : ‖iteratedDeriv 3 (I j) t‖ ≤ C * S j := by
      let u := -y j.castSucc
      let v := y j.succ
      let d := max |u| |v|
      have hu : |u| ≤ R := by simpa only [u, abs_neg] using hy j.castSucc
      have hv : |v| ≤ R := hy j.succ
      have hd : 0 ≤ d := (abs_nonneg u).trans (le_max_left _ _)
      rw [show I j = fun s ↦ openLocalRatioEnergy 1 (q, s * u, s * v) from
        openPathInteriorEnergy_eq_openLocalRatioEnergy _ _ _]
      calc
        _ ≤ B * d ^ 3 := hB' q u v d t hq hd ((max_le hu hv).trans hR')
          (le_max_left _ _) (le_max_right _ _) ht
        _ ≤ C * (|u| ^ 3 + |v| ^ 3) :=
          mul_le_mul (le_max_right _ _) (hCube u v) (pow_nonneg hd _) hC.le
        _ = _ := by unfold u v S; rw [abs_neg]
    have hSum : ‖iteratedDeriv 3 U t‖ ≤ C * ∑ j, S j := by
      unfold U
      rw [iteratedDeriv_fun_sum (fun j _ ↦ (hI j).contDiffAt), Finset.mul_sum]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ hLoc j)
    have hPairs : |y 0| ^ 3 + (∑ j, S j) + |y (Fin.last n)| ^ 3 = 2 * X := by
      unfold S X
      rw [Finset.sum_add_distrib]
      linarith only [Fin.sum_univ_succ (fun j ↦ |y j| ^ 3), Fin.sum_univ_castSucc (fun j ↦ |y j| ^ 3)]
    rw [hEq, iteratedDeriv_fun_add hL.contDiffAt (hU.add hE).contDiffAt,
      iteratedDeriv_fun_add hU.contDiffAt hE.contDiffAt]
    calc
      _ ≤ ‖iteratedDeriv 3 L t‖ + (‖iteratedDeriv 3 U t‖ + ‖iteratedDeriv 3 E t‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
      _ ≤ C * |y 0| ^ 3 + (C * (∑ j, S j) + C * |y (Fin.last n)| ^ 3) :=
        add_le_add hLeft (add_le_add hSum hRight)
      _ = C * (|y 0| ^ 3 + (∑ j, S j) + |y (Fin.last n)| ^ 3) := by ring
      _ = _ := by rw [hPairs]; ring
  let S := Icc (0 : ℝ) 1
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_Icc zero_lt_one
  have hCont (t : ℝ) (ht : t ∈ S) :
      ‖iteratedDerivWithin 3 F S t‖ ≤ 2 * C * X := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hS hF.contDiffAt ht]
    exact hBounds t ht
  have hTaylor := taylor_mean_remainder_bound (n := 2) zero_le_one hF.contDiffOn
    (right_mem_Icc.mpr zero_le_one) hCont
  have hz : (0 : ℝ) ∈ S := left_mem_Icc.mpr zero_le_one
  have hOne : iteratedDerivWithin 1 F S 0 = deriv F 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hS (hF.of_le (by norm_num)).contDiffAt hz, iteratedDeriv_one]
  have hTwo : iteratedDerivWithin 2 F S 0 = y ⬝ᵥ (openPathFlatPrecision q n *ᵥ y) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hS (hF.of_le (by norm_num)).contDiffAt hz,
      show (2 : ℕ) = 1 + 1 by decide, iteratedDeriv_succ, iteratedDeriv_one]
    exact (hasDerivAt_deriv_openPathFlatLineEnergy_precision q r y).deriv
  have hP : taylorWithinEval F 2 S 0 1 = F 0 + deriv F 0 + (y ⬝ᵥ (openPathFlatPrecision q n *ᵥ y)) / 2 := by
    rw [taylorWithinEval_succ F 1 S 0 1, taylorWithinEval_succ F 0 S 0 1,
      taylor_within_zero_eval, hOne, hTwo]
    norm_num [smul_eq_mul]
    ring
  change ‖F 1 - taylorWithinEval F 2 S 0 1‖ ≤ _ at hTaylor
  rw [hP, Real.norm_eq_abs] at hTaylor
  have hE' := openPathCompensatedEnergy_scaled_eq q r y 1
  simp only [one_mul] at hE'
  change openPathCompensatedEnergy q r y = F 1 - F 0 - deriv F 0 at hE'
  rw [hE', show F 1 - F 0 - deriv F 0 - (y ⬝ᵥ (openPathFlatPrecision q n *ᵥ y)) / 2 =
    F 1 - (F 0 + deriv F 0 + (y ⬝ᵥ (openPathFlatPrecision q n *ᵥ y)) / 2) by ring]
  refine hTaylor.trans_eq ?_
  change 2 * C * X * (1 - 0) ^ 3 / (Nat.factorial 2 : ℝ) = C * X
  norm_num
  ring

theorem exists_openPathCompensatedEnergy_cubic_error_sumSquares :
    ∃ C > (0 : ℝ), ∀ (q r R : ℝ), q ∈ Icc 0 1 → r ∈ Icc 0 1 → 0 ≤ R → R ≤ 1 →
      ∀ {n : ℕ} (y : Fin (n + 1) → ℝ), (∀ i, |y i| ≤ R) →
        |openPathCompensatedEnergy q r y - (y ⬝ᵥ (openPathFlatPrecision q n *ᵥ y)) / 2| ≤
          C * R * ∑ i, y i ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_openPathCompensatedEnergy_cubic_error_sumCubes
  refine ⟨C, hC, ?_⟩
  intro q r R hq hr hR hR' n y hy
  refine (h q r R hq hr hR hR' y hy).trans ?_
  have hSum : (∑ i, |y i| ^ 3) ≤ R * ∑ i, y i ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [pow_succ, sq_abs, mul_comm (y i ^ 2)]
    exact mul_le_mul_of_nonneg_right (hy i) (sq_nonneg _)
  exact (mul_le_mul_of_nonneg_left hSum hC.le).trans_eq (by ring)

theorem exists_openPathCompensatedEnergy_cubic_error :
    ∃ C > (0 : ℝ), ∀ (q r R : ℝ), q ∈ Icc 0 1 → r ∈ Icc 0 1 → 0 ≤ R → R ≤ 1 →
      ∀ {n : ℕ} (y : Fin (n + 1) → ℝ), (∀ i, |y i| ≤ R) →
        |openPathCompensatedEnergy q r y - (y ⬝ᵥ (openPathFlatPrecision q n *ᵥ y)) / 2| ≤
          C * ((n + 1 : ℕ) : ℝ) * R ^ 3 := by
  obtain ⟨C, hC, h⟩ := exists_openPathCompensatedEnergy_cubic_error_sumSquares
  refine ⟨C, hC, ?_⟩
  intro q r R hq hr hR hR' n y hy
  have hS : (∑ i, y i ^ 2) ≤ ((n + 1 : ℕ) : ℝ) * R ^ 2 := by
    calc
      _ ≤ ∑ _ : Fin (n + 1), R ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [← sq_abs (y i)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hy i) 2
      _ = _ := by simp
  exact (h q r R hq hr hR hR' y hy).trans
    ((mul_le_mul_of_nonneg_left hS (mul_nonneg hC.le hR)).trans_eq (by ring))

end NHBandPoisson
