module

public import NHBandPoisson.PathScoreCoreMargins
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Bounds for the path energy when the coefficient at the pinned vertex
is decreased by the missing-direction tilt. -/

@[expose] public noncomputable section

namespace NHBandPoisson

/-- The geometric increment bound for a path that can have exceptional energies.
The depth vanishes at the path ends and at bonds incident to an exceptional
vertex. It changes by at most one when moving across adjacent bonds. -/
private theorem openPath_increment_le_of_scores_with_depth {n : ℕ}
    (q : Fin (n+1) → ℝ) (y : Fin n → ℝ) (depth : Fin n → ℕ)
    {δ t g : ℝ} (hδ : 0 < δ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1-δ)
    (hq₀ : ∀ b, 0 ≤ q b) (hq₁ : ∀ b, q b ≤ 1)
    (hInterior : ∀ i, depth i ≠ 0 →
      0 < i.val ∧ i.val+1 < n ∧ q i.castSucc = t ∧ q i.succ = t)
    (hPrev : ∀ i (hi : 0 < i.val),
      depth i ≤ depth ⟨i.val-1, by have := i.isLt; omega⟩ + 1)
    (hNext : ∀ i (hi : i.val+1 < n), depth i ≤ depth ⟨i.val+1, hi⟩ + 1)
    (hg₀ : 0 ≤ g) (hg₁ : g ≤ 1/4) (hs : ∀ i, |openPathEdgeScore q y i| ≤ g) :
    ∀ i, |y i| ≤ max ((1000/δ)*g) (Real.log 20 * (14/(14+δ/1000))^depth i) := by
  let a (i : Fin n) := |y i|
  let τ : ℝ := 14/(14+δ/1000)
  let G : ℝ := (1000/δ)*g
  have hy := openPath_abs_increment_le_logTwenty q y hq₀ hq₁ (fun i ↦ (hs i).trans hg₁)
  have hτ₀ : 0 ≤ τ := by dsimp only [τ]; positivity
  have hτ₁ : τ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  apply local_clipping_le_boundaryBarrier a depth (Real.log_nonneg (by norm_num)) hG hτ₀ hτ₁
    (fun i _ ↦ hy i)
  intro i hd hi
  obtain ⟨hL, hR, h₁, h₂⟩ := hInterior i hd
  let L : Fin n := ⟨i.val-1,by have := i.isLt; omega⟩
  let R : Fin n := ⟨i.val+1,hR⟩
  have hLoc := pathInterior_clipping_bound (u := y L) (w := y R) hδ ht₀ ht₁ (hy i)
  have heq : localScore t (y L) (y i) (y R) = openPathEdgeScore q y i :=
    by
      simp only [openPathEdgeScore, openPathLeftNeighborRatio, openPathRightNeighborRatio,
        dite_eq_left hL, dite_eq_left hR, h₁, h₂, localScore, L, R]
  rw [heq] at hLoc
  have hb : a i ≤ max G (τ * max (a L) (a R)) :=
    hLoc.trans (max_le_max (mul_le_mul_of_nonneg_left (hs i) (by positivity)) le_rfl)
  have hA : a i ≤ τ * max (a L) (a R) := (le_max_iff.mp hb).resolve_left (not_le.mpr hi)
  by_cases h : a L ≤ a R
  · exact ⟨R, hNext i hR, (max_eq_right h) ▸ hA⟩
  · exact ⟨L, hPrev i hL, (max_eq_left (le_of_not_ge h)) ▸ hA⟩

def growingDensityPinEnergyCoefficient {n : ℕ} (r : Fin (n+1)) (q u : ℝ)
    (j : Fin (n+1)) : ℝ :=
  if j = r then q*(1-u) else q

theorem growingDensityPinEnergyCoefficient_mem_Icc {n : ℕ} (r j : Fin (n+1))
    {q u Q : ℝ} (hq : q ∈ Set.Icc 0 Q) (hu : u ∈ Set.Icc 0 1) :
    growingDensityPinEnergyCoefficient r q u j ∈ Set.Icc 0 Q := by
  unfold growingDensityPinEnergyCoefficient
  split
  · exact ⟨mul_nonneg hq.1 (sub_nonneg.mpr hu.2),
      (mul_le_of_le_one_right hq.1 (by linarith [hu.1])).trans hq.2⟩
  · exact hq

/-- The distance to the nearest endpoint bond or bond incident to the pin. -/
def growingDensityPinBondDepth {n : ℕ} (r : Fin (n+1)) (i : Fin n) : ℕ :=
  min (pathBondDepth i) (max (i.val-r.val) (r.val-(i.val+1)))

theorem growingDensityPin_increment_le_of_scores {n : ℕ} (r : Fin (n+1))
    (y : Fin n → ℝ) {δ q u g : ℝ} (hδ : 0 < δ) (hq : q ∈ Set.Icc 0 (1-δ))
    (hu : u ∈ Set.Icc 0 1) (hg₀ : 0 ≤ g) (hg₁ : g ≤ 1/4)
    (hs : ∀ i, |openPathEdgeScore (growingDensityPinEnergyCoefficient r q u) y i| ≤ g) :
    ∀ i, |y i| ≤ max ((1000/δ)*g)
      (Real.log 20 * (14/(14+δ/1000))^growingDensityPinBondDepth r i) := by
  have hqRange (j : Fin (n+1)) := growingDensityPinEnergyCoefficient_mem_Icc r j hq hu
  apply openPath_increment_le_of_scores_with_depth _ y (growingDensityPinBondDepth r)
    hδ hq.1 hq.2 (fun j ↦ (hqRange j).1) (fun j ↦ (hqRange j).2.trans (by linarith))
    ?_ ?_ ?_ hg₀ hg₁ hs
  · intro i hi
    have hL : 0 < i.val := by unfold growingDensityPinBondDepth pathBondDepth at hi; omega
    have hR : i.val+1 < n := by unfold growingDensityPinBondDepth pathBondDepth at hi; omega
    refine ⟨hL, hR, ?_, ?_⟩
    · rw [growingDensityPinEnergyCoefficient, ite_eq_right]
      intro he
      have h := congrArg Fin.val he
      simp only [Fin.val_castSucc] at h
      unfold growingDensityPinBondDepth at hi
      omega
    · rw [growingDensityPinEnergyCoefficient, ite_eq_right]
      intro he
      have h := congrArg Fin.val he
      simp only [Fin.val_succ] at h
      unfold growingDensityPinBondDepth at hi
      omega
  · intro i hi
    have h := i.isLt
    unfold growingDensityPinBondDepth pathBondDepth
    simp only
    omega
  · intro i hi
    unfold growingDensityPinBondDepth pathBondDepth
    simp only
    omega

/-- A uniformly small score gives the pin a positive margin even as the
missing-direction coordinate varies over its full interval. -/
theorem exists_growingDensityPin_margin_of_small_scores {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ d : ℕ, ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ c ≤ 1 ∧
      ∀ {n : ℕ} (r : Fin (n+1)), r.val + 2*d + 3 ≤ n →
        ∀ (y : Fin n → ℝ) {q u : ℝ}, q ∈ Set.Icc 0 (1-δ) → u ∈ Set.Icc 0 1 →
          (∀ i, |openPathEdgeScore (growingDensityPinEnergyCoefficient r q u) y i| ≤ ε) →
            c ≤ openPathVertexMargin (growingDensityPinEnergyCoefficient r q u) y r := by
  let τ : ℝ := 14/(14+δ/1000)
  let K : ℝ := Real.log 20
  have hK : 0 < K := Real.log_pos (by norm_num)
  have hτ₀ : 0 ≤ τ := by dsimp [τ]; positivity
  have hτ₁ : τ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  obtain ⟨d, hd⟩ := exists_pow_lt_of_lt_one (div_pos (show 0 < δ/4 by positivity) hK) hτ₁
  have hTail : K*τ^d ≤ δ/4 := by
    rw [mul_comm]
    exact ((lt_div_iff₀ hK).mp hd).le
  let c : ℝ := δ/2*(1/2400:ℝ)^(d+2)
  let ε : ℝ := min (1/4) (min (δ^2/4000) c)
  have hc : 0 < c := by dsimp [c]; positivity
  have hc₁ : c ≤ 1 := by
    dsimp only [c]
    calc
      _ ≤ δ/2*1 := mul_le_mul_of_nonneg_left
        (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity)
      _ ≤ _ := by linarith
  have hε : 0 < ε := lt_min (by norm_num) (lt_min (by positivity) hc)
  refine ⟨d, ε, c, hε, hc, hc₁, ?_⟩
  intro n r hr y q u hq hu hs
  let Q := growingDensityPinEnergyCoefficient r q u
  have hε₁ : ε ≤ 1/4 := min_le_left _ _
  have hIncrements := growingDensityPin_increment_le_of_scores r y hδ hq hu hε.le hε₁ hs
  have hqRange (j : Fin (n+1)) := growingDensityPinEnergyCoefficient_mem_Icc r j hq hu
  have hy := openPath_abs_increment_le_logTwenty Q y (fun j ↦ (hqRange j).1)
    (fun j ↦ (hqRange j).2.trans (by linarith)) (fun i ↦ (hs i).trans hε₁)
  have hThreshold : (1000/δ)*ε ≤ δ/4 := by
    have hε₂ : ε ≤ δ^2/4000 := (min_le_right _ _).trans (min_le_left _ _)
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hδ).mpr
    linarith
  have hSmall (i : Fin n) (hi : d ≤ growingDensityPinBondDepth r i) : |y i| ≤ δ/4 :=
    (hIncrements i).trans (max_le hThreshold
      ((mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hτ₀ hτ₁.le hi) hK.le).trans hTail))
  let e : Fin n := ⟨r.val+d+1, by omega⟩
  let f : Fin n := ⟨r.val+d+2, by omega⟩
  have hef : e.succ = f.castSucc := Fin.ext rfl
  have he : d ≤ growingDensityPinBondDepth r e := by
    unfold growingDensityPinBondDepth pathBondDepth
    dsimp [e]
    omega
  have hf : d ≤ growingDensityPinBondDepth r f := by
    unfold growingDensityPinBondDepth pathBondDepth
    dsimp [f]
    omega
  have hCore := openPathVertexMargin_of_small_incident_increments Q y hδ hδ' e f hef
    (hqRange e.succ).2 (hSmall e he) (hSmall f hf)
  exact openPathVertexMargin_propagate Q y hy e.succ (by positivity) hCore (d+2)
    (fun i ↦ (hs i).trans ((min_le_right _ _).trans (min_le_right _ _))) r
    (by dsimp [e]; omega) (by dsimp [e]; omega)

/-- The pin response as a function of the path's independent increments. -/
def growingDensityIncrementTilt {n : ℕ} (r : Fin (n+1)) (q : ℝ) (y : Fin n → ℝ) : ℝ :=
  3*q/openPathVertexRatio y r

theorem growingDensityIncrementTilt_mem_Icc {n : ℕ} (r : Fin (n+1))
    {q : ℝ} (hq : 0 ≤ q) (y : Fin n → ℝ) :
    growingDensityIncrementTilt r q y ∈ Set.Icc 0 (3*q) := by
  have hRatio : 1 ≤ openPathVertexRatio y r := by
    have hL : 0 ≤ openPathVertexLeft y r :=
      Finset.sum_nonneg fun i _ ↦ by split <;> positivity
    have hR : 0 ≤ openPathVertexRight y r :=
      Finset.sum_nonneg fun i _ ↦ by split <;> positivity
    unfold openPathVertexRatio
    linarith
  exact ⟨div_nonneg (by positivity) ((zero_le_one : (0:ℝ) ≤ 1).trans hRatio),
    div_le_self (by positivity) hRatio⟩

theorem growingDensityPinVertexMargin_eq {n : ℕ} (r : Fin (n+1)) (q u : ℝ)
    (y : Fin n → ℝ) :
    openPathVertexMargin (growingDensityPinEnergyCoefficient r q u) y r =
      1-(1-u)*growingDensityIncrementTilt r q y := by
  simp only [openPathVertexMargin, growingDensityPinEnergyCoefficient, ite_true,
    growingDensityIncrementTilt]
  ring

theorem growingDensityPinPotential_eq {n : ℕ} (r : Fin (n+1)) (q u : ℝ)
    (y : Fin n → ℝ) :
    openPathPotential (growingDensityPinEnergyCoefficient r q u) y =
      openPathPotential (fun _ ↦ q) y-u*growingDensityIncrementTilt r q y+u*q := by
  classical
  have h : openPathPotential (growingDensityPinEnergyCoefficient r q u) y -
      openPathPotential (fun _ ↦ q) y = -u*growingDensityIncrementTilt r q y+u*q := by
    unfold openPathPotential
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single r]
    · simp only [growingDensityPinEnergyCoefficient, ite_true, ratioEnergy,
        growingDensityIncrementTilt]
      ring
    · intro j _ hj
      simp [growingDensityPinEnergyCoefficient, hj]
    · simp
  linarith only [h]

end NHBandPoisson
