module

public import NHBandPoisson.PathPotential
public import NHBandPoisson.GibbsScore

/-! The path potential along one coordinate translation. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

def openPathCoordinateShift {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (t : ℝ) : Fin n → ℝ :=
  x + Pi.single i t

@[simp] theorem openPathCoordinateShift_zero {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    openPathCoordinateShift x i 0 = x := by simp [openPathCoordinateShift]

@[simp] theorem openPathCoordinateShift_at {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    openPathCoordinateShift x i t i = x i + t := by simp [openPathCoordinateShift]

theorem openPathCoordinateShift_off {n : ℕ} (x : Fin n → ℝ) {i j : Fin n} (t : ℝ) (h : j ≠ i) :
    openPathCoordinateShift x i t j = x j := by simp [openPathCoordinateShift, Pi.single_eq_of_ne h]

theorem openPathLeftNeighborRatio_coordinate {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    openPathLeftNeighborRatio (openPathCoordinateShift x i t) i = openPathLeftNeighborRatio x i := by
  unfold openPathLeftNeighborRatio
  split
  · rename_i hi
    rw [openPathCoordinateShift_off]
    intro he
    have h := congrArg Fin.val he
    change i.val-1 = i.val at h
    omega
  · rfl

theorem openPathRightNeighborRatio_coordinate {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    openPathRightNeighborRatio (openPathCoordinateShift x i t) i = openPathRightNeighborRatio x i := by
  unfold openPathRightNeighborRatio
  split
  · rw [openPathCoordinateShift_off]
    intro he
    have h := congrArg Fin.val he
    change i.val+1 = i.val at h
    omega
  · rfl

theorem hasDerivAt_openPathPotential_coordinate {n : ℕ} (q : Fin (n+1) → ℝ)
    (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    HasDerivAt (fun u ↦ openPathPotential q (openPathCoordinateShift x i u))
      (openPathEdgeScore q (openPathCoordinateShift x i t) i) t := by
  have he (u : ℝ) : (fun j ↦ x j + u * (Pi.single i (1 : ℝ) : Fin n → ℝ) j) =
      openPathCoordinateShift x i u := by
    funext j
    change x j + u * (Pi.single i (1 : ℝ) : Fin n → ℝ) j =
      x j + (Pi.single i u : Fin n → ℝ) j
    by_cases hj : j = i <;> simp [hj]
  have h := hasDerivAt_openPathPotential q x (Pi.single i 1) t
  simp_rw [he] at h
  have hs : (∑ j, (Pi.single i (1 : ℝ) : Fin n → ℝ) j *
      openPathEdgeScore q (openPathCoordinateShift x i t) j) =
      openPathEdgeScore q (openPathCoordinateShift x i t) i := by
    simp [Pi.single_apply, ite_mul, Finset.sum_ite_eq']
  rwa [hs] at h

noncomputable def bondResponseOwnSlope (q b t : ℝ) : ℝ :=
  let s := Real.exp t
  let D := 1+s+b
  s*ratioEnergySlope q D + s^2*ratioEnergyCurvature q D

theorem hasDerivAt_bondResponse_exp_own (q b t : ℝ) (hb : 0 ≤ b) :
    HasDerivAt (fun u ↦ bondResponse q (Real.exp u) b) (bondResponseOwnSlope q b t) t := by
  let D (u : ℝ) := 1+Real.exp u+b
  have hp (u : ℝ) : 0 < D u := by dsimp only [D]; positivity
  have hD : HasDerivAt D (Real.exp t) t := ((Real.hasDerivAt_exp t).const_add 1).add_const b
  have hR : HasDerivAt (fun u ↦ ratioEnergySlope q (D u))
      (ratioEnergyCurvature q (D t) * Real.exp t) t := by
    change HasDerivAt (ratioEnergySlope q ∘ D) _ t
    exact (hasDerivAt_ratioEnergySlope (s := q) (hp t).ne').comp t hD
  have he : (fun u ↦ bondResponse q (Real.exp u) b) =
      (fun u ↦ Real.exp u * ratioEnergySlope q (D u)) := by
    funext u
    unfold bondResponse ratioEnergySlope
    change Real.exp u / D u * (1-3*q/D u) = Real.exp u * (1/D u - 3*q/(D u)^2)
    field_simp [(hp u).ne']
  rw [he]
  convert (Real.hasDerivAt_exp t).fun_mul hR using 1
  change Real.exp t*ratioEnergySlope q (D t) + (Real.exp t)^2*ratioEnergyCurvature q (D t) =
    Real.exp t*ratioEnergySlope q (D t) + Real.exp t*(ratioEnergyCurvature q (D t)*Real.exp t)
  ring

theorem abs_bondResponseOwnSlope_le (q b t : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hb : 0 ≤ b) :
    |bondResponseOwnSlope q b t| ≤ 11 := by
  let s := Real.exp t
  let D := 1+s+b
  have hs : 0 ≤ s := (Real.exp_pos _).le
  have hD₁ : 1 ≤ D := by dsimp only [D]; linarith
  have hD : 0 < D := zero_lt_one.trans_le hD₁
  have hsD : s ≤ D := by dsimp only [D]; linarith
  have hD₂ : D ≤ D^2 := by rw [pow_two]; exact le_mul_of_one_le_right hD.le hD₁
  have hD₃ : D^2 ≤ D^3 := by rw [pow_succ]; exact le_mul_of_one_le_right (sq_nonneg D) hD₁
  have hs₂ : s^2 ≤ D^2 := pow_le_pow_left₀ hs hsD _
  have hF (c r d : ℝ) (hc : 0 ≤ c) (hr : 0 ≤ r) (hh : r ≤ d) (hd : 0 < d) :
      c*q*r/d ≤ c := by
    apply (div_le_iff₀ hd).mpr
    calc
      _ ≤ c*1*r := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq₁ hc) hr
      _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hh hc
  have hA : s/D ≤ 1 := (div_le_one hD).mpr hsD
  have hB : 3*q*s/D^2 ≤ 3 := hF 3 s (D^2) (by norm_num) hs (hsD.trans hD₂) (pow_pos hD _)
  have hC : s^2/D^2 ≤ 1 := (div_le_one (pow_pos hD _)).mpr hs₂
  have hE : 6*q*s^2/D^3 ≤ 6 := hF 6 (s^2) (D^3) (by norm_num) (sq_nonneg _) (hs₂.trans hD₃) (pow_pos hD _)
  have he : bondResponseOwnSlope q b t = (s/D-3*q*s/D^2) +
      (-(s^2/D^2)+6*q*s^2/D^3) := by
    change s*ratioEnergySlope q D + s^2*ratioEnergyCurvature q D = _
    unfold ratioEnergySlope ratioEnergyCurvature
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  have hl : |s/D-3*q*s/D^2| ≤ 4 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ s/D), abs_of_nonneg (by positivity : 0 ≤ 3*q*s/D^2)]
    linarith
  have hr : |-(s^2/D^2)+6*q*s^2/D^3| ≤ 7 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ s^2/D^2),
      abs_of_nonneg (by positivity : 0 ≤ 6*q*s^2/D^3)]
    linarith
  linarith

theorem openPathEdgeScore_coordinate_eq {n : ℕ} (q : Fin (n+1) → ℝ)
    (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    openPathEdgeScore q (openPathCoordinateShift x i t) i =
      bondResponse (q i.castSucc) (Real.exp (x i+t)) (openPathLeftNeighborRatio x i) -
      bondResponse (q i.succ) (Real.exp (-(x i+t))) (openPathRightNeighborRatio x i) := by
  rw [openPathEdgeScore, openPathCoordinateShift_at, openPathLeftNeighborRatio_coordinate,
    openPathRightNeighborRatio_coordinate]

noncomputable def openPathEdgeScoreCoordinateSlope {n : ℕ} (q : Fin (n+1) → ℝ)
    (x : Fin n → ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  bondResponseOwnSlope (q i.castSucc) (openPathLeftNeighborRatio x i) (x i+t) +
    bondResponseOwnSlope (q i.succ) (openPathRightNeighborRatio x i) (-(x i+t))

theorem hasDerivAt_openPathEdgeScore_coordinate {n : ℕ} (q : Fin (n+1) → ℝ)
    (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    HasDerivAt (fun u ↦ openPathEdgeScore q (openPathCoordinateShift x i u) i)
      (openPathEdgeScoreCoordinateSlope q x i t) t := by
  let L := openPathLeftNeighborRatio x i
  let R := openPathRightNeighborRatio x i
  have hL : 0 ≤ L := by unfold L openPathLeftNeighborRatio; split <;> positivity
  have hR : 0 ≤ R := by unfold R openPathRightNeighborRatio; split <;> positivity
  have hD : HasDerivAt (fun u : ℝ ↦ x i+u) 1 t := (hasDerivAt_id t).const_add _
  have hl := (hasDerivAt_bondResponse_exp_own (q i.castSucc) L (x i+t) hL).comp t hD
  have hr := (hasDerivAt_bondResponse_exp_own (q i.succ) R (-(x i+t)) hR).comp t hD.neg
  have h := hl.sub hr
  convert h using 1
  · funext u
    exact openPathEdgeScore_coordinate_eq q x i u
  · simp [openPathEdgeScoreCoordinateSlope, L, R]

theorem abs_openPathEdgeScoreCoordinateSlope_le {n : ℕ} (q : Fin (n+1) → ℝ)
    (hq₀ : ∀ b, 0 ≤ q b) (hq₁ : ∀ b, q b ≤ 1) (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    |openPathEdgeScoreCoordinateSlope q x i t| ≤ 22 := by
  have hL : 0 ≤ openPathLeftNeighborRatio x i := by unfold openPathLeftNeighborRatio; split <;> positivity
  have hR : 0 ≤ openPathRightNeighborRatio x i := by unfold openPathRightNeighborRatio; split <;> positivity
  unfold openPathEdgeScoreCoordinateSlope
  exact (abs_add_le _ _).trans ((add_le_add
    (abs_bondResponseOwnSlope_le _ _ _ (hq₀ _) (hq₁ _) hL)
    (abs_bondResponseOwnSlope_le _ _ _ (hq₀ _) (hq₁ _) hR)).trans (by norm_num))

/-- The energy has a uniform quadratic upper bound along a single path
increment, including a bond incident to an endpoint. -/
theorem openPathPotential_coordinate_taylor_upper {n : ℕ} (q : Fin (n+1) → ℝ)
    (hq₀ : ∀ b, 0 ≤ q b) (hq₁ : ∀ b, q b ≤ 1) (x : Fin n → ℝ) (i : Fin n) (a : ℝ) :
    openPathPotential q (openPathCoordinateShift x i a) ≤
      openPathPotential q x + a * openPathEdgeScore q x i + 11*a^2 := by
  let F (t : ℝ) := openPathPotential q (openPathCoordinateShift x i (t*a))
  let G (t : ℝ) := a * openPathEdgeScore q (openPathCoordinateShift x i (t*a)) i
  let D (t : ℝ) := a^2 * openPathEdgeScoreCoordinateSlope q x i (t*a)
  have hF (t : ℝ) : HasDerivAt F (G t) t := by
    have h := (hasDerivAt_openPathPotential_coordinate q x i (t*a)).comp t
      ((hasDerivAt_id t).mul_const a)
    convert h using 1
    · rfl
    · dsimp only [G]
      ring
  have hG (t : ℝ) : HasDerivAt G (D t) t := by
    have h := ((hasDerivAt_openPathEdgeScore_coordinate q x i (t*a)).comp t
      ((hasDerivAt_id t).mul_const a)).const_mul a
    convert h using 1
    · rfl
    · change a^2 * openPathEdgeScoreCoordinateSlope q x i (t*a) =
        a * (openPathEdgeScoreCoordinateSlope q x i (t*a) * (1*a))
      ring
  have hD (t : ℝ) : D t ≤ 22*a^2 := by
    have hr := (le_abs_self _).trans (abs_openPathEdgeScoreCoordinateSlope_le q hq₀ hq₁ x i (t*a))
    exact (mul_le_mul_of_nonneg_left hr (sq_nonneg _)).trans_eq (mul_comm _ _)
  have h := quadratic_upper_of_second_derivative hF hG (fun t _ ↦ hD t)
  simp only [F,G, one_mul, zero_mul, openPathCoordinateShift_zero] at h
  linarith

end NHBandPoisson
