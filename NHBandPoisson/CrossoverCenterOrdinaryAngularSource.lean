module

public import NHBandPoisson.CrossoverSourceAngularLocal
public import NHBandPoisson.CrossoverSourceDeterminantLimit

/-! The ordinary finite angular source is uniformly approximated by its
site orbital average on the small-step radial tube. -/

@[expose] public noncomputable section

open Matrix Filter
open scoped Matrix.Norms.Elementwise Topology

namespace NHBandPoisson

variable {k l : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "U" => ComplexUnitary (Fin k)
local notation "J" => Fin (l + 1)

def crossoverCenterOrdinaryAngularFactor (d : Fin k → ℂ) (N : ℝ) (n : ℕ)
    (R : J → M) (Y : J → U) : ℂ :=
  ∏ i, (ginibreRingOrdinaryRedistributedFactor
      (fun a ↦ ((Real.sqrt N)⁻¹ : ℂ) * d a) R Y i /
    ginibreRingOrdinaryRedistributedFactor (fun _ ↦ 0) R Y i) ^ n

def crossoverCenterAngularOrbitalAverage (d : Fin k → ℂ) (Y : J → U) : ℂ :=
  (∑ i, ((Y i).valᴴ * Matrix.diagonal d * (Y i).val * (Matrix.diagonal d)ᴴ).trace) /
    (l + 1 : ℂ)

private theorem norm_centerOrbitalMatrix_le (D : M) (v : U) :
    ‖D * v.val * Dᴴ * v.valᴴ‖ ≤ (k : ℝ)^3 * ‖D‖^2 := by
  have hv : ‖v.val‖ ≤ 1 :=
    (Matrix.norm_le_iff zero_le_one).mpr (norm_complexUnitary_entry_le_one v)
  refine (norm_mul_four_ginibre D v.val Dᴴ v.valᴴ).trans ?_
  rw [Matrix.norm_conjTranspose, Matrix.norm_conjTranspose]
  exact (show (k : ℝ)^3 * ‖D‖ * ‖v.val‖ * ‖D‖ * ‖v.val‖ ≤
    (k : ℝ)^3 * ‖D‖ * 1 * ‖D‖ * 1 by gcongr).trans_eq (by ring)

private theorem trace_centerOrbitalMatrix (D : M) (v : U) :
    (D * v.val * Dᴴ * v.valᴴ).trace = (v.valᴴ * D * v.val * Dᴴ).trace := by
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

private theorem norm_scaled_trace_sum_le {n : ℕ} {N a : ℝ} (hN : 0 < N)
    (B : J → M) (hB : ∀ i, ‖B i‖ ≤ a) :
    ‖(n : ℂ) * (N : ℂ)⁻¹ * ∑ i, (B i).trace‖ ≤ (k : ℝ) * a *
      ((n : ℝ) * ((l + 1 : ℕ) : ℝ) / N) := by
  rw [norm_mul, norm_mul, Complex.norm_natCast, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hN.le]
  calc
    _ ≤ ((n : ℝ) * N⁻¹) * ∑ i, ‖(B i).trace‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ ((n : ℝ) * N⁻¹) * ∑ _i : J, (k : ℝ) * a := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
      exact (norm_trace_le_card_mul_entrywise_norm _).trans
        (mul_le_mul_of_nonneg_left (hB i) (Nat.cast_nonneg _))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem norm_crossoverCenterAngularOrbitalAverage_le (d : Fin k → ℂ) (Y : J → U) :
    ‖crossoverCenterAngularOrbitalAverage d Y‖ ≤ (k : ℝ)^4 * ‖Matrix.diagonal d‖^2 := by
  let D := Matrix.diagonal d
  have h := norm_scaled_trace_sum_le (n := 1) (N := ((l+1 : ℕ) : ℝ))
    (by positivity) (fun i ↦ D * (Y i).val * Dᴴ * (Y i).valᴴ)
    (fun i ↦ norm_centerOrbitalMatrix_le D (Y i))
  simp only [Nat.cast_one, one_mul, div_self (show (((l+1 : ℕ) : ℝ)) ≠ 0 by positivity),
    mul_one, trace_centerOrbitalMatrix] at h
  unfold crossoverCenterAngularOrbitalAverage
  rw [show (l + 1 : ℂ) = (((l+1 : ℕ) : ℝ) : ℂ) by push_cast; rfl, div_eq_inv_mul]
  exact h.trans_eq (by ring)

set_option maxHeartbeats 2250000 in
theorem exists_norm_crossoverCenterOrdinaryAngularFactor_sub_exp_le
    {D₀ ε : ℝ} (hε : 0 < ε) :
    ∃ s > 0, ∃ N₀ > 0, ∀ {l n : ℕ} {N : ℝ}, 3 ≤ l + 1 → N₀ ≤ N →
      (n : ℝ) * ((l + 1 : ℕ) : ℝ) / N ≤ 2 →
      ∀ (d : Fin k → ℂ) (R : Fin (l + 1) → M) (Y : Fin (l + 1) → U),
        ‖Matrix.diagonal d‖ ≤ D₀ →
        (∀ i, ‖R i - (1 : M)‖ ≤ s) →
        (∀ i, ‖(Y (finRotate (l + 1) i)).val - (Y i).val‖ ≤ s) →
        ‖crossoverCenterOrdinaryAngularFactor d N n R Y -
          Complex.exp ((((n : ℝ) * ((l + 1 : ℕ) : ℝ) / N : ℝ) : ℂ) *
            crossoverCenterAngularOrbitalAverage d Y)‖ ≤ ε := by
  obtain ⟨δ, hδ, C, hC, hTaylor⟩ := exists_norm_crossoverSourceDeterminant_sub_exp_le (k := k)
  let c := (2 * (k : ℝ)^5 + (k : ℝ)^4) * D₀^2
  let a := (k : ℝ)^3 * D₀^2
  let K := c + a
  have hc : 0 ≤ c := by unfold c; positivity
  have ha : 0 ≤ a := by unfold a; positivity
  have hK : 0 ≤ K := add_nonneg hc ha
  let e := min 1 (ε / (4 * Real.exp (2 * (k : ℝ) * a)))
  have he : 0 < e := lt_min zero_lt_one (by positivity)
  let η := min 1 (e / (2 * (k : ℝ) * c + 1))
  have hη : 0 < η := lt_min zero_lt_one (by positivity)
  obtain ⟨r, hr, hNear⟩ := exists_ginibreInverse_near_one (k := k) hη
  let s := r / ((k : ℝ) + 1)
  let E := min 1 (ε / (4 * Real.exp (2 * (k : ℝ) * K)))
  have hE : 0 < E := lt_min zero_lt_one (by positivity)
  let N₀ := max 1 (max (K / δ) ((2 * C * K^2) / E))
  have hN₀ : 0 < N₀ := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨s, by unfold s; positivity, N₀, hN₀, ?_⟩
  intro l n N hL hNN hScale d R Y hd hR hY
  let D := Matrix.diagonal d
  let B (i : Fin (l + 1)) := (R i)⁻¹ * ginibreRingRadialShift d Y i
  let O (i : Fin (l + 1)) := D * (Y i).val * Dᴴ * (Y i).valᴴ
  let σ : ℝ := (n : ℝ) * ((l + 1 : ℕ) : ℝ) / N
  have hN := hN₀.trans_le hNN
  have hσ : 0 ≤ σ := by unfold σ; positivity
  have hσ₂ : σ ≤ 2 := hScale
  have hOne : ‖(1 : M)‖ ≤ 1 := (Matrix.norm_le_iff zero_le_one).mpr (fun i j ↦ by
    by_cases h : i = j <;> simp [Matrix.one_apply, h])
  have hR' (i : Fin (l + 1)) : IsUnit (R i).det ∧ ‖(R i)⁻¹ - (1 : M)‖ < η :=
    hNear _ ((hR i).trans (div_le_self hr.le (by linarith [Nat.cast_nonneg (α := ℝ) k])))
  have hΓ (i : Fin (l + 1)) :
      IsUnit (ginibreRingRadialAngularFactor Y i).det ∧
        ‖(ginibreRingRadialAngularFactor Y i)⁻¹ - (1 : M)‖ < η := by
    refine hNear _ ((norm_ginibreRingRadialAngularFactor_sub_one_le hL Y
      (by unfold s; positivity) hY i).trans ?_)
    calc
      _ ≤ ((k : ℝ) + 1) * s := by gcongr; linarith [Nat.cast_nonneg (α := ℝ) k]
      _ = r := by unfold s; field_simp
  have hLocal (i : Fin (l + 1)) : ‖B i - O i‖ ≤ c * η := by
    have hInv : ‖(ginibreRingRadialAngularFactor Y i)⁻¹‖ ≤ 2 := by
      rw [show (ginibreRingRadialAngularFactor Y i)⁻¹ =
        (ginibreRingRadialAngularFactor Y i)⁻¹ - 1 + 1 by abel]
      exact (norm_add_le _ _).trans
        ((add_le_add (((hΓ i).2.le).trans (min_le_left _ _)) hOne).trans_eq (by norm_num))
    exact (norm_crossoverSourceAngular_sub_orbital_le d Y (R i) i hη.le
      (hΓ i).1 hInv (hΓ i).2.le (hR' i).2.le).trans (by dsimp only [c]; gcongr)
  have hO (i : Fin (l + 1)) : ‖O i‖ ≤ a :=
    (norm_centerOrbitalMatrix_le D (Y i)).trans (by dsimp only [a, D]; gcongr)
  have hB (i : Fin (l + 1)) : ‖B i‖ ≤ K := by
    rw [show B i = B i - O i + O i by abel]
    exact (norm_add_le _ _).trans (add_le_add ((hLocal i).trans
      (mul_le_of_le_one_right hc (min_le_left _ _))) (hO i))
  let P := (n : ℂ) * (N : ℂ)⁻¹ * ∑ i, (B i).trace
  let Q := (n : ℂ) * (N : ℂ)⁻¹ * ∑ i, (O i).trace
  have hQ : Q = (σ : ℂ) * crossoverCenterAngularOrbitalAverage d Y := by
    simp only [Q, O, σ, crossoverCenterAngularOrbitalAverage, trace_centerOrbitalMatrix,
      Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast]
    push_cast
    dsimp only [D]
    field_simp
  have hQB := norm_scaled_trace_sum_le hN O hO (n := n)
  have hPQ : ‖P - Q‖ ≤ e := by
    have h := norm_scaled_trace_sum_le hN (fun i ↦ B i - O i) hLocal (n := n)
    simp only [Matrix.trace_sub, Finset.sum_sub_distrib, mul_sub] at h
    change ‖P - Q‖ ≤ (k : ℝ) * (c * η) * σ at h
    refine h.trans ?_
    calc
      _ ≤ (2 * (k : ℝ) * c + 1) * η := by
        calc
          _ ≤ (k : ℝ) * (c * η) * 2 := by gcongr
          _ = (2 * (k : ℝ) * c) * η := by ring
          _ ≤ _ := by gcongr; linarith
      _ ≤ (2 * (k : ℝ) * c + 1) * (e / (2 * (k : ℝ) * c + 1)) := by
        exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = _ := by field_simp
  have hExp : ‖Complex.exp P - Complex.exp Q‖ ≤ ε / 2 := by
    rw [show Complex.exp P - Complex.exp Q =
        Complex.exp Q * (Complex.exp (P - Q) - 1) by
        rw [mul_sub, ← Complex.exp_add, add_sub_cancel, mul_one], norm_mul]
    have hA : ‖Complex.exp Q‖ ≤ Real.exp (2 * (k : ℝ) * a) := by
      refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (hQB.trans ?_))
      calc
        _ ≤ (k : ℝ) * a * 2 := by gcongr
        _ = _ := by ring
    calc
      _ ≤ Real.exp (2 * (k : ℝ) * a) * (2 * e) :=
        mul_le_mul hA ((Complex.norm_exp_sub_one_le (hPQ.trans (min_le_left _ _))).trans
          (by gcongr)) (norm_nonneg _) (by positivity)
      _ ≤ Real.exp (2 * (k : ℝ) * a) * (2 *
          (ε / (4 * Real.exp (2 * (k : ℝ) * a)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
          (by positivity)
      _ = _ := by field_simp; ring
  have hP : crossoverCenterOrdinaryAngularFactor d N n R Y =
      ∏ i, ((1 : M) + (N : ℂ)⁻¹ • B i).det ^ n := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hΓ' := (hΓ i).1
    rw [ginibreRingRadialAngularFactor, Matrix.det_mul] at hΓ'
    have hLower : IsUnit (ginibreRingAngularLower Y i).det :=
      isUnit_of_mul_isUnit_left hΓ'
    rw [ginibreRingOrdinaryRedistributedFactor_div_center _ _ _ _ hLower (hR' i).1,
      ginibreRingRadialShift_smul_source, Matrix.mul_smul]
    have hScalar : ((Real.sqrt N)⁻¹ : ℂ) * star ((Real.sqrt N)⁻¹ : ℂ) = (N : ℂ)⁻¹ := by
      rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        ← mul_inv, Real.mul_self_sqrt hN.le, Complex.ofReal_inv]
    rw [hScalar]
  have hSmall : K / N ≤ δ := by
    have hKN : K / δ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hNN
    exact (div_le_iff₀ hN).mpr ((div_le_iff₀ hδ).mp hKN |>.trans_eq (mul_comm _ _))
  have hDiff : C * K^2 * σ / N ≤ E := by
    have hEN : (2 * C * K^2) / E ≤ N :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hNN
    apply (div_le_iff₀ hN).mpr
    calc
      _ ≤ C * K^2 * 2 := by gcongr
      _ = 2 * C * K^2 := by ring
      _ ≤ N * E := (div_le_iff₀ hE).mp hEN
      _ = _ := mul_comm _ _
  have hFin : ‖crossoverCenterOrdinaryAngularFactor d N n R Y - Complex.exp P‖ ≤ ε / 2 := by
    rw [hP]
    refine (hTaylor hN hK hSmall (hDiff.trans (min_le_left _ _)) B hB).trans ?_
    calc
      _ ≤ (2 * Real.exp (2 * (k : ℝ) * K)) * E := by
        refine mul_le_mul ?_ hDiff (by positivity) (by positivity)
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
        change (k : ℝ) * K * σ ≤ _
        calc
          _ ≤ (k : ℝ) * K * 2 := by gcongr
          _ = _ := by ring
      _ ≤ (2 * Real.exp (2 * (k : ℝ) * K)) * (ε / (4 * Real.exp (2 * (k : ℝ) * K))) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = _ := by field_simp; ring
  rw [← hQ]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (Complex.exp P) _).trans
    ((add_le_add hFin hExp).trans_eq (by ring))

end NHBandPoisson
