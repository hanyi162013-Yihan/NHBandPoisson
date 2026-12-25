module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Instances.Real.Lemmas

/-! The ring energy from equations (1.2)–(1.3) and its directional derivatives. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

noncomputable def neighborhoodRatio (previous current : ℝ) : ℝ :=
  1 + Real.exp (-previous) + Real.exp current

theorem neighborhoodRatio_pos (x y : ℝ) : 0 < neighborhoodRatio x y := by
  unfold neighborhoodRatio
  positivity

noncomputable def ratioEnergy (s D : ℝ) : ℝ :=
  Real.log (D / 3) + s * (3 / D - 1)

noncomputable def ratioEnergySlope (s D : ℝ) : ℝ :=
  1 / D - 3 * s / D ^ 2

noncomputable def ratioEnergyCurvature (s D : ℝ) : ℝ :=
  -1 / D ^ 2 + 6 * s / D ^ 3

noncomputable def localEnergy (s x y : ℝ) : ℝ :=
  ratioEnergy s (neighborhoodRatio x y)

noncomputable def neighborhoodSlope (x y u v : ℝ) : ℝ :=
  (-u) * Real.exp (-x) + v * Real.exp y

noncomputable def neighborhoodCurvature (x y u v : ℝ) : ℝ :=
  u ^ 2 * Real.exp (-x) + v ^ 2 * Real.exp y

noncomputable def localEnergyCurvature (s x y u v : ℝ) : ℝ :=
  let D := neighborhoodRatio x y
  ratioEnergyCurvature s D * neighborhoodSlope x y u v ^ 2 +
    ratioEnergySlope s D * neighborhoodCurvature x y u v

theorem hasDerivAt_ratioEnergy {s D : ℝ} (hD : D ≠ 0) :
    HasDerivAt (ratioEnergy s) (ratioEnergySlope s D) D := by
  have hlog := ((hasDerivAt_id D).div_const 3).log (div_ne_zero hD (by norm_num))
  have hdiv := (hasDerivAt_const D (3 : ℝ)).div (hasDerivAt_id D) hD
  have h : HasDerivAt (ratioEnergy s) (1 / 3 / (D / 3) + s * ((0 * D - 3 * 1) / D ^ 2)) D :=
    hlog.add ((hdiv.sub_const 1).const_mul s)
  convert h using 1
  unfold ratioEnergySlope
  field_simp
  ring

theorem hasDerivAt_ratioEnergySlope {s D : ℝ} (hD : D ≠ 0) :
    HasDerivAt (ratioEnergySlope s) (ratioEnergyCurvature s D) D := by
  have h₁ := (hasDerivAt_const D (1 : ℝ)).div (hasDerivAt_id D) hD
  have h₂ := (hasDerivAt_const D (3 * s)).div ((hasDerivAt_id D).pow 2) (pow_ne_zero _ hD)
  have h : HasDerivAt (ratioEnergySlope s)
      ((0 * D - 1 * 1) / D ^ 2 - (0 * D ^ 2 - 3 * s * (2 * D ^ 1 * 1)) / (D ^ 2) ^ 2) D :=
    h₁.sub h₂
  convert h using 1
  unfold ratioEnergyCurvature
  field_simp
  ring

theorem hasDerivAt_exp_affine (x u t : ℝ) :
    HasDerivAt (fun t ↦ Real.exp (x + t * u)) (Real.exp (x + t * u) * u) t := by
  simpa only [Pi.add_apply, id_eq, one_mul, zero_add] using
    ((hasDerivAt_const t x).add ((hasDerivAt_id t).mul_const u)).exp

theorem hasDerivAt_exp_neg_affine (x u t : ℝ) :
    HasDerivAt (fun t ↦ Real.exp (-(x + t * u))) (Real.exp (-(x + t * u)) * (-u)) t := by
  simpa only [Pi.add_apply, Pi.neg_apply, id_eq, one_mul, zero_add] using
    ((hasDerivAt_const t x).add ((hasDerivAt_id t).mul_const u)).neg.exp

private theorem hasDerivAt_neighborhoodRatio (x y u v t : ℝ) :
    HasDerivAt (fun t ↦ neighborhoodRatio (x + t * u) (y + t * v))
      (neighborhoodSlope (x + t * u) (y + t * v) u v) t := by
  have h := ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_exp_neg_affine x u t)).add
    (hasDerivAt_exp_affine y v t)
  convert h using 1
  · funext a
    rfl
  · unfold neighborhoodSlope
    ring

private theorem hasDerivAt_neighborhoodSlope (x y u v t : ℝ) :
    HasDerivAt (fun t ↦ neighborhoodSlope (x + t * u) (y + t * v) u v)
      (neighborhoodCurvature (x + t * u) (y + t * v) u v) t := by
  have h := ((hasDerivAt_exp_neg_affine x u t).const_mul (-u)).add
    ((hasDerivAt_exp_affine y v t).const_mul v)
  convert h using 1
  · funext a
    rfl
  · unfold neighborhoodCurvature
    ring

theorem hasDerivAt_localEnergy (s x y u v t : ℝ) :
    HasDerivAt (fun t ↦ localEnergy s (x + t * u) (y + t * v))
      (ratioEnergySlope s (neighborhoodRatio (x + t * u) (y + t * v)) *
        neighborhoodSlope (x + t * u) (y + t * v) u v) t := by
  exact (hasDerivAt_ratioEnergy (s := s)
    (neighborhoodRatio_pos (x + t * u) (y + t * v)).ne').comp t
      (hasDerivAt_neighborhoodRatio x y u v t)

theorem hasDerivAt_deriv_localEnergy (s x y u v t : ℝ) :
    HasDerivAt (deriv (fun t ↦ localEnergy s (x + t * u) (y + t * v)))
      (localEnergyCurvature s (x + t * u) (y + t * v) u v) t := by
  let D : ℝ → ℝ := fun t ↦ neighborhoodRatio (x + t * u) (y + t * v)
  let D₁ : ℝ → ℝ := fun t ↦ neighborhoodSlope (x + t * u) (y + t * v) u v
  have hfirst : deriv (fun t ↦ localEnergy s (x + t * u) (y + t * v)) =
      fun t ↦ ratioEnergySlope s (D t) * D₁ t :=
    funext fun t ↦ (hasDerivAt_localEnergy s x y u v t).deriv
  rw [hfirst]
  have hslope := (hasDerivAt_ratioEnergySlope (s := s)
    (neighborhoodRatio_pos (x + t * u) (y + t * v)).ne').comp t
      (hasDerivAt_neighborhoodRatio x y u v t)
  have h := hslope.mul (hasDerivAt_neighborhoodSlope x y u v t)
  convert h using 1
  · funext a
    rfl
  · simp only [localEnergyCurvature, Function.comp_apply]
    ring

/-- The previous increment in the energy is taken around the cyclic ring. -/
noncomputable def periodicEnergy (s : ℝ) {ℓ : ℕ} (x : Fin ℓ → ℝ) : ℝ :=
  ∑ i, localEnergy s (x ((finRotate ℓ).symm i)) (x i)

noncomputable def periodicEnergyCurvature (s : ℝ) {ℓ : ℕ} (x h : Fin ℓ → ℝ) : ℝ :=
  ∑ i, localEnergyCurvature s (x ((finRotate ℓ).symm i)) (x i)
    (h ((finRotate ℓ).symm i)) (h i)

/-- The second derivative along a line in increment coordinates. -/
theorem hasDerivAt_deriv_periodicEnergy (s : ℝ) {ℓ : ℕ} (x h : Fin ℓ → ℝ) (t : ℝ) :
    HasDerivAt (deriv (fun t ↦ periodicEnergy s (fun i ↦ x i + t * h i)))
      (periodicEnergyCurvature s (fun i ↦ x i + t * h i) h) t := by
  let e := (finRotate ℓ).symm
  let f (i : Fin ℓ) (t : ℝ) := localEnergy s (x (e i) + t * h (e i)) (x i + t * h i)
  have hfirst : deriv (fun t ↦ periodicEnergy s (fun i ↦ x i + t * h i)) =
      fun t ↦ ∑ i, deriv (f i) t := by
    funext w
    have hd (i : Fin ℓ) : HasDerivAt (f i) (deriv (f i) w) w :=
      (hasDerivAt_localEnergy s (x (e i)) (x i) (h (e i)) (h i) w).differentiableAt.hasDerivAt
    exact (HasDerivAt.fun_sum fun i _ ↦ hd i).deriv
  rw [hfirst]
  exact HasDerivAt.fun_sum fun i _ ↦
    hasDerivAt_deriv_localEnergy s (x (e i)) (x i) (h (e i)) (h i) t

theorem periodicEnergy_zero (s : ℝ) (ℓ : ℕ) :
    periodicEnergy s (0 : Fin ℓ → ℝ) = 0 := by
  simp [periodicEnergy, localEnergy, ratioEnergy, neighborhoodRatio]
  norm_num

theorem localEnergyCurvature_at_flat (s u v : ℝ) :
    localEnergyCurvature s 0 0 u v =
      (1 - s) / 3 * (u ^ 2 + v ^ 2) + (2 * s - 1) / 9 * (v - u) ^ 2 := by
  simp only [localEnergyCurvature, neighborhoodRatio, neighborhoodSlope,
    neighborhoodCurvature, ratioEnergySlope, ratioEnergyCurvature, neg_zero,
    Real.exp_zero, mul_one]
  ring

theorem periodicEnergyCurvature_at_flat (s : ℝ) {ℓ : ℕ} (h : Fin ℓ → ℝ) :
    periodicEnergyCurvature s 0 h =
      2 * (1 - s) / 3 * (∑ i, h i ^ 2) +
        (2 * s - 1) / 9 * (∑ i, (h i - h ((finRotate ℓ).symm i)) ^ 2) := by
  unfold periodicEnergyCurvature
  simp_rw [Pi.zero_apply, localEnergyCurvature_at_flat, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  rw [Finset.sum_add_distrib, Equiv.sum_comp _ (fun i ↦ h i ^ 2)]
  ring

private theorem localEnergyCurvature_at_flat_lower {s δ : ℝ} (hs : 0 ≤ s)
    (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1) (hbulk : s ≤ 1 - δ) (u v : ℝ) :
    δ / 9 * (u ^ 2 + v ^ 2) ≤ localEnergyCurvature s 0 0 u v := by
  rw [localEnergyCurvature_at_flat]
  have hp : 0 ≤ u ^ 2 + v ^ 2 := by positivity
  by_cases hsign : 0 ≤ (2 * s - 1) / 9
  · nlinarith only [mul_le_mul_of_nonneg_right (show δ / 9 ≤ (1 - s) / 3 by linarith) hp,
      mul_nonneg hsign (sq_nonneg (v - u))]
  · have hsquare : (v - u) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by
      nlinarith only [sq_nonneg (u + v)]
    have hlo := mul_le_mul_of_nonpos_left hsquare (le_of_not_ge hsign)
    have hδ' := mul_le_mul_of_nonneg_right (show δ / 9 ≤ (1 + s) / 9 by linarith) hp
    nlinarith only [hlo, hδ']

/-- The Hessian at the flat profile is uniformly coercive across all ring lengths. -/
theorem periodicEnergyCurvature_at_flat_lower {s δ : ℝ} (hs : 0 ≤ s)
    (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1) (hbulk : s ≤ 1 - δ) {ℓ : ℕ} (h : Fin ℓ → ℝ) :
    2 * δ / 9 * (∑ i, h i ^ 2) ≤ periodicEnergyCurvature s 0 h := by
  have hp := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    localEnergyCurvature_at_flat_lower hs hδ₀ hδ hbulk (h ((finRotate ℓ).symm i)) (h i)
  simp_rw [← Finset.mul_sum, Finset.sum_add_distrib] at hp
  rw [Equiv.sum_comp _ (fun i ↦ h i ^ 2)] at hp
  unfold periodicEnergyCurvature
  simp only [Pi.zero_apply]
  convert hp using 1
  ring

private theorem continuous_localEnergyCurvature :
    Continuous (fun p : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) ↦
      localEnergyCurvature p.1.1 p.2.1 p.2.2 p.1.2.1 p.1.2.2) := by
  let T := (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
  let D (p : T) := neighborhoodRatio p.2.1 p.2.2
  have hD : Continuous D := by
    unfold D neighborhoodRatio
    fun_prop
  have hD₀ (p : T) : D p ≠ 0 := (neighborhoodRatio_pos _ _).ne'
  have hS : Continuous (fun p : T ↦ neighborhoodSlope p.2.1 p.2.2 p.1.2.1 p.1.2.2) := by
    unfold neighborhoodSlope
    fun_prop
  have hC : Continuous (fun p : T ↦ neighborhoodCurvature p.2.1 p.2.2 p.1.2.1 p.1.2.2) := by
    unfold neighborhoodCurvature
    fun_prop
  have hg : Continuous (fun p : T ↦ p.1.1) := continuous_fst.fst
  have hfirst : Continuous (fun p : T ↦ ratioEnergySlope p.1.1 (D p)) :=
    (continuous_const.div hD hD₀).sub
      ((hg.const_mul _).div (hD.pow 2) fun p ↦ pow_ne_zero _ (hD₀ p))
  have hsecond : Continuous (fun p : T ↦ ratioEnergyCurvature p.1.1 (D p)) :=
    (continuous_const.div (hD.pow 2) (fun p ↦ pow_ne_zero _ (hD₀ p))).add
      ((hg.const_mul _).div (hD.pow 3) fun p ↦ pow_ne_zero _ (hD₀ p))
  exact (hsecond.mul (hS.pow 2)).add (hfirst.mul hC)

private theorem localEnergyCurvature_smul (s x y u v a : ℝ) :
    localEnergyCurvature s x y (a * u) (a * v) =
      a ^ 2 * localEnergyCurvature s x y u v := by
  simp only [localEnergyCurvature, neighborhoodSlope, neighborhoodCurvature]
  ring

set_option maxHeartbeats 500000 in
/-- Uniform local coercivity on the increment cube near the flat profile.
The radius depends only on the bulk margin. -/
theorem exists_periodicEnergyCurvature_lower {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ η > 0, ∀ (s : ℝ), 0 ≤ s → s ≤ 1 - δ →
      ∀ (ℓ : ℕ) (x h : Fin ℓ → ℝ), (∀ i, |x i| ≤ η) →
        δ / 9 * (∑ i, h i ^ 2) ≤ periodicEnergyCurvature s x h := by
  let sphere : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 = 1}
  have hsphere : IsCompact sphere := by
    apply ((isCompact_Icc (α := ℝ) (a := -1) (b := 1)).prod
      (isCompact_Icc (α := ℝ) (a := -1) (b := 1))).of_isClosed_subset
    · exact isClosed_eq ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
    · rintro ⟨u, v⟩ h
      change u ^ 2 + v ^ 2 = 1 at h
      exact ⟨⟨by nlinarith [sq_nonneg v], by nlinarith [sq_nonneg v]⟩,
        ⟨by nlinarith [sq_nonneg u], by nlinarith [sq_nonneg u]⟩⟩
  let K := Set.Icc (0 : ℝ) (1 - δ) ×ˢ sphere
  have hK : IsCompact K := isCompact_Icc.prod hsphere
  let G (p : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)) :=
    localEnergyCurvature p.1.1 p.2.1 p.2.2 p.1.2.1 p.1.2.2
  let O := {p | δ / 18 < G p}
  have hO : IsOpen O := isOpen_lt continuous_const continuous_localEnergyCurvature
  have hbase : K ×ˢ ({(0, 0)} : Set (ℝ × ℝ)) ⊆ O := by
    rintro ⟨⟨s, u, v⟩, p⟩ ⟨⟨hs, hnorm⟩, hp⟩
    change p = (0, 0) at hp
    subst p
    change u ^ 2 + v ^ 2 = 1 at hnorm
    have hlo := localEnergyCurvature_at_flat_lower hs.1 hδ₀.le hδ₁ hs.2 u v
    rw [hnorm, mul_one] at hlo
    exact (show δ / 18 < δ / 9 by linarith).trans_le hlo
  obtain ⟨U, V, _, hV, hKU, h0V, hUV⟩ :=
    generalized_tube_lemma hK isCompact_singleton hO hbase
  have hzeroV : (0 : ℝ × ℝ) ∈ V := h0V (Set.mem_singleton_iff.mpr rfl)
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hV (0 : ℝ × ℝ) hzeroV
  have hlocal (s x y u v : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1 - δ)
      (hx : |x| ≤ ε / 2) (hy : |y| ≤ ε / 2) :
      δ / 18 * (u ^ 2 + v ^ 2) ≤ localEnergyCurvature s x y u v := by
    have hxy : (x, y) ∈ V := hb (by
      rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
      exact (max_le hx hy).trans_lt (half_lt_self hε))
    by_cases hz : u ^ 2 + v ^ 2 = 0
    · have hu : u = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg v, sq_nonneg u])
      have hv : v = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg u, sq_nonneg v])
      simp [hu, hv, localEnergyCurvature, neighborhoodSlope, neighborhoodCurvature]
    · let a := Real.sqrt (u ^ 2 + v ^ 2)
      have ha : 0 < a := Real.sqrt_pos_of_pos (lt_of_le_of_ne (by positivity) (Ne.symm hz))
      have ha₂ : a ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt (by positivity)
      have hn : (u / a) ^ 2 + (v / a) ^ 2 = 1 := by
        rw [div_pow, div_pow, ← add_div, ← ha₂, div_self (pow_ne_zero _ ha.ne')]
      have hK' : (s, u / a, v / a) ∈ K := ⟨⟨hs, hs'⟩, hn⟩
      have hm : ((s, u / a, v / a), (x, y)) ∈ U ×ˢ V := ⟨hKU hK', hxy⟩
      have hgood : δ / 18 < localEnergyCurvature s x y (u / a) (v / a) := hUV hm
      calc
        _ = δ / 18 * a ^ 2 := by rw [ha₂]
        _ ≤ a ^ 2 * localEnergyCurvature s x y (u / a) (v / a) :=
          by simpa only [mul_comm (δ / 18)] using
            mul_le_mul_of_nonneg_left hgood.le (sq_nonneg a)
        _ = _ := by
          simp only [← localEnergyCurvature_smul, ← mul_div_assoc,
            mul_div_cancel_left₀ _ ha.ne']
  refine ⟨ε / 2, half_pos hε, ?_⟩
  intro s hs hs' ℓ x h hx
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    hlocal s (x ((finRotate ℓ).symm i)) (x i) (h ((finRotate ℓ).symm i)) (h i)
      hs hs' (hx ((finRotate ℓ).symm i)) (hx i)
  simp_rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  rw [Equiv.sum_comp _ (fun i ↦ h i ^ 2)] at hsum
  unfold periodicEnergyCurvature
  convert hsum using 1
  ring

end NHBandPoisson
