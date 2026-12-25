module

public import NHBandPoisson.OpenPathCompensatedCubicError
public import NHBandPoisson.QuadraticTaylorRemainderLipschitz

/-! The signed cubic remainder is locally Lipschitz in the sum of
absolute increment differences, with a squared-radius coefficient. -/

@[expose] public noncomputable section

open Set
open scoped BigOperators Matrix

namespace NHBandPoisson

def openLocalRatioSlice (b q : ℝ) (x : ℝ × ℝ) : ℝ :=
  openLocalRatioEnergy b (q, x.1, x.2)

theorem contDiff_openLocalRatioSlice (b q : ℝ) (hb : 0 ≤ b) :
    ContDiff ℝ 3 (openLocalRatioSlice b q) := by
  unfold openLocalRatioSlice
  exact (contDiff_openLocalRatioEnergy b hb).comp (by fun_prop)

theorem exists_openLocalRatioSlice_deriv_bound (b : ℝ) (hb : 0 ≤ b) :
    ∃ C > (0 : ℝ), ∀ q ∈ Icc (0 : ℝ) 1, ∀ x : ℝ × ℝ, ‖x‖ ≤ 1 →
      ‖iteratedFDeriv ℝ 3 (openLocalRatioSlice b q) x‖ ≤ C := by
  let K : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ (Icc (-1) 1 ×ˢ Icc (-1) 1)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hF := contDiff_openLocalRatioEnergy b hb
  have hC : Continuous (fun x ↦ ‖iteratedFDeriv ℝ 3 (openLocalRatioEnergy b) x‖) :=
    (hF.continuous_iteratedFDeriv (by norm_num)).norm
  obtain ⟨D, hD⟩ := hK.bddAbove_image hC.continuousOn
  refine ⟨max 1 D, by positivity, ?_⟩
  intro q hq x hx
  let L := ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)
  have hL (y : ℝ × ℝ) : L y = (0, y) := rfl
  have he : openLocalRatioSlice b q = (fun y ↦ openLocalRatioEnergy b ((q, (0, 0)) + y)) ∘ L := by
    funext y
    simp only [openLocalRatioSlice, Function.comp_apply, hL, Prod.mk_add_mk, add_zero]
    congr 1
    exact congrArg (fun z : ℝ × ℝ ↦ (q, z)) (zero_add y).symm
  have hS : ContDiff ℝ 3 (fun y ↦ openLocalRatioEnergy b ((q, (0, 0)) + y)) :=
    hF.comp (contDiff_const.add contDiff_id)
  have hx' : (q, x) ∈ K := by
    have h := max_le_iff.mp (show max |x.1| |x.2| ≤ 1 by simpa only [Prod.norm_def, Real.norm_eq_abs] using hx)
    exact ⟨hq, abs_le.mp h.1, abs_le.mp h.2⟩
  rw [he, L.iteratedFDeriv_comp_right hS x (by norm_num), iteratedFDeriv_comp_add_left]
  have hBound : ‖iteratedFDeriv ℝ 3 (openLocalRatioEnergy b) ((q, (0, 0)) + L x)‖ ≤ max 1 D := by
    rw [hL, Prod.mk_add_mk, add_zero, show ((0, 0) : ℝ × ℝ) = 0 from rfl, zero_add]
    exact (hD (mem_image_of_mem _ hx')).trans (le_max_right _ _)
  have hLnorm : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    rw [hL, one_mul]
    change max ‖(0 : ℝ)‖ ‖y‖ ≤ ‖y‖
    rw [norm_zero, max_eq_right (norm_nonneg y)]
  have h := (iteratedFDeriv ℝ 3 (openLocalRatioEnergy b) ((q, (0, 0)) + L x)).norm_compContinuousLinearMap_le
    (fun _ ↦ L)
  change ‖(iteratedFDeriv ℝ 3 (openLocalRatioEnergy b) ((q, (0, 0)) + L x)).compContinuousLinearMap
    (fun _ ↦ L)‖ ≤ _ at h
  exact h.trans ((mul_le_mul hBound
    (by simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_pow] using
      (pow_le_pow_left₀ (norm_nonneg L) hLnorm 3)) (by positivity) (by positivity)).trans_eq (mul_one _))

private theorem exists_openLocalRatioSlice_remainder_le (b : ℝ) (hb : 0 ≤ b) :
    ∃ C > (0 : ℝ), ∀ q ∈ Icc (0 : ℝ) 1, ∀ R ∈ Icc (0 : ℝ) 1, ∀ x y : ℝ × ℝ,
      ‖x‖ ≤ R → ‖y‖ ≤ R →
      |quadraticTaylorRemainder (openLocalRatioSlice b q) x -
        quadraticTaylorRemainder (openLocalRatioSlice b q) y| ≤ C * R ^ 2 * ‖x - y‖ := by
  obtain ⟨C, hC, hD⟩ := exists_openLocalRatioSlice_deriv_bound b hb
  refine ⟨C, hC, ?_⟩
  intro q hq R hR x y hx hy
  rw [← Real.norm_eq_abs]
  exact norm_sub_quadraticTaylorRemainder_le (contDiff_openLocalRatioSlice b q hb)
    hR.1 hC.le (fun z hz ↦ hD q hq z (hz.trans hR.2)) hx hy

def openPathCompensatedRemainder {n : ℕ} (q r : ℝ) (y : Fin (n + 1) → ℝ) : ℝ :=
  openPathCompensatedEnergy q r y - (y ⬝ᵥ (openPathFlatPrecision q n *ᵥ y)) / 2

theorem openPathCompensatedRemainder_eq_sum {n : ℕ} (q r : ℝ) (y : Fin (n + 1) → ℝ) :
    openPathCompensatedRemainder q r y =
      quadraticTaylorRemainder (openLocalRatioSlice 0 q) (y 0, 0) +
      ((∑ j : Fin n, quadraticTaylorRemainder (openLocalRatioSlice 1 q) (-y j.castSucc, y j.succ)) +
        quadraticTaylorRemainder (openLocalRatioSlice 0 r) (-y (Fin.last n), 0)) := by
  let L := openPathEndpointEnergy q (y 0)
  let E := openPathEndpointEnergy r (-y (Fin.last n))
  let I (j : Fin n) := openPathInteriorEnergy q (y j.castSucc) (y j.succ)
  let U (t : ℝ) := ∑ j, I j t
  let F := openPathFlatLineEnergy q r y
  let R (f : ℝ → ℝ) := f 1 - f 0 - deriv f 0 - iteratedDeriv 2 f 0 / 2
  have hL : ContDiff ℝ 3 L := by
    rw [show L = fun t : ℝ ↦ openLocalRatioEnergy 0 (q, t * y 0, 0) from openPathEndpointEnergy_eq_openLocalRatioEnergy _ _]
    exact (contDiff_openLocalRatioEnergy _ le_rfl).comp (by fun_prop)
  have hE : ContDiff ℝ 3 E := by
    rw [show E = fun t : ℝ ↦ openLocalRatioEnergy 0 (r, t * -y (Fin.last n), 0) from
      openPathEndpointEnergy_eq_openLocalRatioEnergy _ _]
    exact (contDiff_openLocalRatioEnergy _ le_rfl).comp (by fun_prop)
  have hI (j : Fin n) : ContDiff ℝ 3 (I j) := by
    rw [show I j = fun t : ℝ ↦ openLocalRatioEnergy 1 (q, t * -y j.castSucc, t * y j.succ) from
      openPathInteriorEnergy_eq_openLocalRatioEnergy _ _ _]
    exact (contDiff_openLocalRatioEnergy _ zero_le_one).comp (by fun_prop)
  have hU : ContDiff ℝ 3 U := ContDiff.sum fun j _ ↦ hI j
  have hF : F = fun t ↦ L t + (U t + E t) := funext (openPathFlatLineEnergy_eq q r y)
  have hL' : quadraticTaylorRemainder (openLocalRatioSlice 0 q) (y 0, 0) = R L := by
    have h := quadraticTaylorRemainder_eq_line ((contDiff_openLocalRatioSlice 0 q le_rfl).of_le (by norm_num))
      (y 0, 0)
    have he : (fun t : ℝ ↦ openLocalRatioSlice 0 q (t • (y 0, 0))) = L := by
      rw [show L = _ from openPathEndpointEnergy_eq_openLocalRatioEnergy _ _]
      simp only [openLocalRatioSlice, Prod.smul_mk, smul_eq_mul, mul_zero]
    change _ = R (fun t : ℝ ↦ openLocalRatioSlice 0 q (t • (y 0, 0))) at h
    rw [he] at h
    exact h
  have hE' : quadraticTaylorRemainder (openLocalRatioSlice 0 r) (-y (Fin.last n), 0) = R E := by
    have h := quadraticTaylorRemainder_eq_line ((contDiff_openLocalRatioSlice 0 r le_rfl).of_le (by norm_num))
      (-y (Fin.last n), 0)
    have he : (fun t : ℝ ↦ openLocalRatioSlice 0 r (t • (-y (Fin.last n), 0))) = E := by
      rw [show E = _ from openPathEndpointEnergy_eq_openLocalRatioEnergy _ _]
      simp only [openLocalRatioSlice, Prod.smul_mk, smul_eq_mul, mul_zero]
    change _ = R (fun t : ℝ ↦ openLocalRatioSlice 0 r (t • (-y (Fin.last n), 0))) at h
    rw [he] at h
    exact h
  have hI' (j : Fin n) : quadraticTaylorRemainder (openLocalRatioSlice 1 q) (-y j.castSucc, y j.succ) = R (I j) := by
    have h := quadraticTaylorRemainder_eq_line ((contDiff_openLocalRatioSlice 1 q zero_le_one).of_le (by norm_num))
      (-y j.castSucc, y j.succ)
    have he : (fun t : ℝ ↦ openLocalRatioSlice 1 q (t • (-y j.castSucc, y j.succ))) = I j := by
      rw [show I j = _ from openPathInteriorEnergy_eq_openLocalRatioEnergy _ _ _]
      simp only [openLocalRatioSlice, Prod.smul_mk, smul_eq_mul]
    change _ = R (fun t : ℝ ↦ openLocalRatioSlice 1 q (t • (-y j.castSucc, y j.succ))) at h
    rw [he] at h
    exact h
  have hR : openPathCompensatedRemainder q r y = R F := by
    have hE' := openPathCompensatedEnergy_scaled_eq q r y 1
    simp only [one_mul] at hE'
    change openPathCompensatedEnergy q r y = F 1 - F 0 - deriv F 0 at hE'
    unfold openPathCompensatedRemainder R
    rw [hE', show (2 : ℕ) = 1 + 1 by decide, iteratedDeriv_succ, iteratedDeriv_one,
      (hasDerivAt_deriv_openPathFlatLineEnergy_precision q r y).deriv]
  simp only [hR, hL', hE', hI', R, hF]
  rw [deriv_fun_add (hL.differentiable (by norm_num) _)
    ((hU.add hE).differentiable (by norm_num) _),
    deriv_fun_add (hU.differentiable (by norm_num) _) (hE.differentiable (by norm_num) _),
    iteratedDeriv_fun_add (n := 2) (hL.of_le (by norm_num)).contDiffAt
      ((hU.add hE).of_le (by norm_num)).contDiffAt,
    iteratedDeriv_fun_add (n := 2) (hU.of_le (by norm_num)).contDiffAt (hE.of_le (by norm_num)).contDiffAt]
  unfold U
  rw [deriv_fun_sum (fun j _ ↦ (hI j).differentiable (by norm_num) _),
    iteratedDeriv_fun_sum (fun j _ ↦ ((hI j).of_le (by norm_num)).contDiffAt)]
  simp only [Finset.sum_sub_distrib, ← Finset.sum_div]
  ring

theorem exists_openPathCompensatedRemainder_lipschitz :
    ∃ C > (0 : ℝ), ∀ (q r R : ℝ), q ∈ Icc 0 1 → r ∈ Icc 0 1 → R ∈ Icc 0 1 →
      ∀ {n : ℕ} (x y : Fin (n + 1) → ℝ), (∀ i, |x i| ≤ R) → (∀ i, |y i| ≤ R) →
        |openPathCompensatedRemainder q r x - openPathCompensatedRemainder q r y| ≤
          C * R ^ 2 * ∑ i, |x i - y i| := by
  obtain ⟨A, hA, hEnd⟩ := exists_openLocalRatioSlice_remainder_le 0 le_rfl
  obtain ⟨B, hB, hInt⟩ := exists_openLocalRatioSlice_remainder_le 1 zero_le_one
  let C := max A B
  have hC : 0 < C := hA.trans_le (le_max_left _ _)
  refine ⟨2 * C, by positivity, ?_⟩
  intro q r R hq hr hR n x y hx hy
  let d (i : Fin (n + 1)) := |x i - y i|
  let e (q u v : ℝ) := |quadraticTaylorRemainder (openLocalRatioSlice 0 q) (u, 0) -
    quadraticTaylorRemainder (openLocalRatioSlice 0 q) (v, 0)|
  let i (z : Fin (n + 1) → ℝ) (j : Fin n) :=
    quadraticTaylorRemainder (openLocalRatioSlice 1 q) (-z j.castSucc, z j.succ)
  have hEndpoint (p : ℝ) (hp : p ∈ Icc 0 1) (u v : ℝ) (hu : |u| ≤ R) (hv : |v| ≤ R) :
      e p u v ≤ C * R ^ 2 * |u - v| := by
    have hU : ‖(u, (0 : ℝ))‖ ≤ R := by simpa [Prod.norm_def, abs_nonneg] using hu
    have hV : ‖(v, (0 : ℝ))‖ ≤ R := by simpa [Prod.norm_def, abs_nonneg] using hv
    have hd : ‖(u, (0 : ℝ)) - (v, 0)‖ = |u - v| := by simp [Prod.norm_def, abs_nonneg]
    exact (hEnd p hp R hR _ _ hU hV).trans (by
      rw [hd]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) (abs_nonneg _))
  have hLeft : e q (x 0) (y 0) ≤ C * R ^ 2 * d 0 := hEndpoint q hq _ _ (hx _) (hy _)
  have hRight : e r (-x (Fin.last n)) (-y (Fin.last n)) ≤ C * R ^ 2 * d (Fin.last n) := by
    simpa only [abs_neg, neg_sub_neg, abs_sub_comm, d] using
      hEndpoint r hr (-x (Fin.last n)) (-y (Fin.last n)) (by simpa using hx _) (by simpa using hy _)
  have hInterior (j : Fin n) : |i x j - i y j| ≤ C * R ^ 2 * (d j.castSucc + d j.succ) := by
    have hX : ‖(-x j.castSucc, x j.succ)‖ ≤ R := by
      simpa only [Prod.norm_def, Real.norm_eq_abs, abs_neg, max_le_iff] using And.intro (hx j.castSucc) (hx j.succ)
    have hY : ‖(-y j.castSucc, y j.succ)‖ ≤ R := by
      simpa only [Prod.norm_def, Real.norm_eq_abs, abs_neg, max_le_iff] using And.intro (hy j.castSucc) (hy j.succ)
    have hD : ‖(-x j.castSucc, x j.succ) - (-y j.castSucc, y j.succ)‖ ≤ d j.castSucc + d j.succ := by
      change max |-x j.castSucc - -y j.castSucc| |x j.succ - y j.succ| ≤ _
      rw [neg_sub_neg, abs_sub_comm (y j.castSucc) (x j.castSucc)]
      exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
    exact (hInt q hq R hR _ _ hX hY).trans (mul_le_mul
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) hD (norm_nonneg _) (by positivity))
  have hSum : |(∑ j, i x j) - ∑ j, i y j| ≤ C * R ^ 2 * ∑ j : Fin n, (d j.castSucc + d j.succ) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hInterior j)
  have hPairs : d 0 + (∑ j : Fin n, (d j.castSucc + d j.succ)) + d (Fin.last n) = 2 * ∑ j, d j := by
    rw [Finset.sum_add_distrib]
    linarith only [Fin.sum_univ_succ d, Fin.sum_univ_castSucc d]
  rw [openPathCompensatedRemainder_eq_sum, openPathCompensatedRemainder_eq_sum]
  let l (z : Fin (n + 1) → ℝ) := quadraticTaylorRemainder (openLocalRatioSlice 0 q) (z 0, 0)
  let r' (z : Fin (n + 1) → ℝ) := quadraticTaylorRemainder (openLocalRatioSlice 0 r) (-z (Fin.last n), 0)
  change |l x + ((∑ j, i x j) + r' x) - (l y + ((∑ j, i y j) + r' y))| ≤ _
  rw [show l x + ((∑ j, i x j) + r' x) - (l y + ((∑ j, i y j) + r' y)) =
    (l x - l y) + (((∑ j, i x j) - ∑ j, i y j) + (r' x - r' y)) by ring]
  exact ((abs_add_le _ _).trans (add_le_add hLeft ((abs_add_le _ _).trans (add_le_add hSum hRight)))).trans_eq (by
    change _ = 2 * C * R ^ 2 * ∑ j, d j
    rw [show C * R ^ 2 * d 0 + (C * R ^ 2 * (∑ j : Fin n, (d j.castSucc + d j.succ)) +
      C * R ^ 2 * d (Fin.last n)) =
      C * R ^ 2 * (d 0 + (∑ j : Fin n, (d j.castSucc + d j.succ)) + d (Fin.last n)) by ring, hPairs]
    ring)

private theorem abs_localQuadraticTaylorRemainder_sub_le_of_changedCoordinates
    {b C R T : ℝ} (hC : 0 ≤ C) (hR : R ≤ 1)
    {q : ℝ} (hq : q ∈ Icc 0 1)
    (hLocal : ∀ q ∈ Icc (0 : ℝ) 1, ∀ A ∈ Icc (0 : ℝ) 1, ∀ x y : ℝ × ℝ,
      ‖x‖ ≤ A → ‖y‖ ≤ A →
      |quadraticTaylorRemainder (openLocalRatioSlice b q) x -
        quadraticTaylorRemainder (openLocalRatioSlice b q) y| ≤ C * A ^ 2 * ‖x - y‖)
    {x y : ℝ × ℝ} (hx : ‖x‖ ≤ R)
    (hy₁ : |y.1| ≤ |x.1|) (hy₂ : |y.2| ≤ |x.2|)
    (hd₁ : |x.1 - y.1| ≤ |x.1|) (hd₂ : |x.2 - y.2| ≤ |x.2|)
    (he₁ : |x.1| ≤ T → x.1 = y.1) (he₂ : |x.2| ≤ T → x.2 = y.2) :
    |quadraticTaylorRemainder (openLocalRatioSlice b q) x -
      quadraticTaylorRemainder (openLocalRatioSlice b q) y| ≤
      C * R * ((if T < |x.1| then x.1 ^ 2 else 0) + (if T < |x.2| then x.2 ^ 2 else 0)) := by
  let A := ‖x‖
  have hA₀ : 0 ≤ A := norm_nonneg x
  have hY : ‖y‖ ≤ A := by
    change max |y.1| |y.2| ≤ max |x.1| |x.2|
    exact max_le_max hy₁ hy₂
  have hD : ‖x - y‖ ≤ A := by
    change max |x.1 - y.1| |x.2 - y.2| ≤ max |x.1| |x.2|
    exact max_le_max hd₁ hd₂
  have hR₀ : 0 ≤ R := hA₀.trans hx
  by_cases hAT : A ≤ T
  · have hX₁ : |x.1| ≤ T := (le_max_left |x.1| |x.2|).trans hAT
    have hX₂ : |x.2| ≤ T := (le_max_right |x.1| |x.2|).trans hAT
    have he : x = y := Prod.ext (he₁ hX₁) (he₂ hX₂)
    simp only [he, sub_self, abs_zero]
    split_ifs <;> positivity
  have hSquare : A ^ 2 ≤ (if T < |x.1| then x.1 ^ 2 else 0) + (if T < |x.2| then x.2 ^ 2 else 0) := by
    have hAT' : T < A := lt_of_not_ge hAT
    rcases le_total |x.1| |x.2| with hc | hc
    · have hA : A = |x.2| := max_eq_right hc
      rw [hA] at hAT' ⊢
      rw [ite_eq_left hAT', sq_abs]
      exact le_add_of_nonneg_left (by split_ifs <;> positivity)
    · have hA : A = |x.1| := max_eq_left hc
      rw [hA] at hAT' ⊢
      rw [ite_eq_left hAT', sq_abs]
      exact le_add_of_nonneg_right (by split_ifs <;> positivity)
  calc
    _ ≤ C * A ^ 2 * ‖x - y‖ := hLocal q hq A ⟨hA₀, hx.trans hR⟩ x y le_rfl hY
    _ ≤ C * A ^ 2 * R := mul_le_mul_of_nonneg_left (hD.trans hx) (by positivity)
    _ = C * R * A ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hSquare (mul_nonneg hC (hA₀.trans hx))

theorem exists_openPathCompensatedRemainder_sub_le_of_changedCoordinates :
    ∃ C > (0 : ℝ), ∀ (q r R T : ℝ), q ∈ Icc 0 1 → r ∈ Icc 0 1 → R ∈ Icc 0 1 → 0 ≤ T →
      ∀ {n : ℕ} (x y : Fin (n + 1) → ℝ), (∀ i, |x i| ≤ R) →
        (∀ i, |y i| ≤ |x i|) → (∀ i, |x i - y i| ≤ |x i|) →
        (∀ i, |x i| ≤ T → x i = y i) →
        |openPathCompensatedRemainder q r x - openPathCompensatedRemainder q r y| ≤
          C * R * (∑ i, if T < |x i| then x i ^ 2 else 0) := by
  obtain ⟨A, hA, hEnd⟩ := exists_openLocalRatioSlice_remainder_le 0 le_rfl
  obtain ⟨B, hB, hInt⟩ := exists_openLocalRatioSlice_remainder_le 1 zero_le_one
  let C := max A B
  have hC : 0 < C := hA.trans_le (le_max_left _ _)
  refine ⟨2 * C, by positivity, ?_⟩
  intro q r R T hq hr hR hT n x y hx hy hd he
  let a (i : Fin (n + 1)) : ℝ := if T < |x i| then x i ^ 2 else 0
  let l (z : Fin (n + 1) → ℝ) := quadraticTaylorRemainder (openLocalRatioSlice 0 q) (z 0, 0)
  let r' (z : Fin (n + 1) → ℝ) := quadraticTaylorRemainder (openLocalRatioSlice 0 r) (-z (Fin.last n), 0)
  let I (z : Fin (n + 1) → ℝ) (j : Fin n) :=
    quadraticTaylorRemainder (openLocalRatioSlice 1 q) (-z j.castSucc, z j.succ)
  have ha (i : Fin (n + 1)) : 0 ≤ a i := by unfold a; split_ifs <;> positivity
  have hEndPoint (p u v : ℝ) (hp : p ∈ Icc 0 1) (hu : |u| ≤ R) (hv : |v| ≤ |u|)
      (huv : |u - v| ≤ |u|) (heq : |u| ≤ T → u = v) :
      |quadraticTaylorRemainder (openLocalRatioSlice 0 p) (u, 0) -
        quadraticTaylorRemainder (openLocalRatioSlice 0 p) (v, 0)| ≤
        C * R * (if T < |u| then u ^ 2 else 0) := by
    have hU : ‖(u, (0 : ℝ))‖ ≤ R := by simpa [Prod.norm_def, abs_nonneg] using hu
    have h := abs_localQuadraticTaylorRemainder_sub_le_of_changedCoordinates
      hA.le hR.2 (b := 0) (T := T) hp hEnd (y := (v, 0)) hU hv (by simp) huv (by simp) heq (fun _ ↦ rfl)
    have h' : (if T < |u| then u ^ 2 else 0) ≥ 0 := by split_ifs <;> positivity
    exact (by simpa only [abs_zero, not_lt.mpr hT, ite_false, add_zero] using h :
      _ ≤ A * R * (if T < |u| then u ^ 2 else 0)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hR.1) h')
  have hL : |l x - l y| ≤ C * R * a 0 := hEndPoint q _ _ hq (hx _) (hy _) (hd _) (he _)
  have hR' : |r' x - r' y| ≤ C * R * a (Fin.last n) := by
    have h := hEndPoint r (-x (Fin.last n)) (-y (Fin.last n)) hr
      (by simpa only [abs_neg] using hx (Fin.last n))
      (by simpa only [abs_neg] using hy (Fin.last n))
      (by simpa only [neg_sub_neg, abs_neg, abs_sub_comm] using hd (Fin.last n))
      (fun hj ↦ congrArg Neg.neg (he (Fin.last n) (by simpa only [abs_neg] using hj)))
    simpa only [r', a, abs_neg, neg_sq] using h
  have hI (j : Fin n) : |I x j - I y j| ≤ C * R * (a j.castSucc + a j.succ) := by
    have hX : ‖(-x j.castSucc, x j.succ)‖ ≤ R := by
      change max |-x j.castSucc| |x j.succ| ≤ R
      rw [abs_neg]
      exact max_le (hx _) (hx _)
    have h := abs_localQuadraticTaylorRemainder_sub_le_of_changedCoordinates
      hB.le hR.2 (T := T) hq hInt (y := (-y j.castSucc, y j.succ)) hX
      (by simpa only [abs_neg] using hy j.castSucc) (hy j.succ)
      (by simpa only [neg_sub_neg, abs_neg, abs_sub_comm] using hd j.castSucc) (hd j.succ)
      (fun hj ↦ congrArg Neg.neg (he j.castSucc (by simpa only [abs_neg] using hj))) (he j.succ)
    exact (by simpa only [abs_neg, neg_sq, I, a] using h : _ ≤ B * R * (a j.castSucc + a j.succ)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hR.1) (add_nonneg (ha _) (ha _)))
  have hS : |(∑ j, I x j) - ∑ j, I y j| ≤ C * R * ∑ j : Fin n, (a j.castSucc + a j.succ) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hI j)
  have hPairs : a 0 + (∑ j : Fin n, (a j.castSucc + a j.succ)) + a (Fin.last n) = 2 * ∑ j, a j := by
    rw [Finset.sum_add_distrib]
    linarith only [Fin.sum_univ_succ a, Fin.sum_univ_castSucc a]
  rw [openPathCompensatedRemainder_eq_sum, openPathCompensatedRemainder_eq_sum]
  change |l x + ((∑ j, I x j) + r' x) - (l y + ((∑ j, I y j) + r' y))| ≤ 2 * C * R * ∑ j, a j
  rw [show l x + ((∑ j, I x j) + r' x) - (l y + ((∑ j, I y j) + r' y)) =
    (l x - l y) + (((∑ j, I x j) - ∑ j, I y j) + (r' x - r' y)) by ring]
  exact ((abs_add_le _ _).trans (add_le_add hL ((abs_add_le _ _).trans (add_le_add hS hR')))).trans_eq (by
    calc
      _ = C * R * (a 0 + (∑ j : Fin n, (a j.castSucc + a j.succ)) + a (Fin.last n)) := by ring
      _ = _ := by rw [hPairs]; ring)

end NHBandPoisson
