module

public import NHBandPoisson.CrossoverCompactBridgeWindowLaw
public import NHBandPoisson.GinibreSpectralBridgeMaximum

/-! At a short lattice distance, only the corresponding short dyadic
blocks contribute to the compact path's modulus of continuity. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)

def crossoverCompactGridPairs (L r : ℕ) : Finset (Fin (L+1)×Fin (L+1)) :=
  Finset.univ.filter (fun p ↦ p.1.val≤p.2.val ∧ p.2.val-p.1.val≤2^r)

theorem crossoverCompactGridPairs_nonempty (L r : ℕ) :
    (crossoverCompactGridPairs L r).Nonempty :=
  ⟨(0,0),Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp⟩⟩

def crossoverCompactGridModulus {k L : ℕ} (r : ℕ) (x : Fin L→G[k]) : ℝ :=
  (crossoverCompactGridPairs L r).sup' (crossoverCompactGridPairs_nonempty L r)
    (fun p ↦ ginibreUnitaryChordalLength (ginibreGroupIntervalProduct x p.1.val p.2.val))

theorem measurable_crossoverCompactGridModulus (k L r : ℕ) :
    Measurable (crossoverCompactGridModulus (k:=k) (L:=L) r) := by
  let f (p : Fin (L+1)×Fin (L+1)) (x : Fin L→G[k]) :=
    ginibreUnitaryChordalLength (ginibreGroupIntervalProduct x p.1.val p.2.val)
  have hf (p : Fin (L+1)×Fin (L+1)) : Measurable (f p) :=
    measurable_ginibreUnitaryChordalLength.comp (measurable_ginibreGroupIntervalProduct L _ _)
  have h := Finset.measurable_sup' (s:=crossoverCompactGridPairs L r) (f:=f)
    (crossoverCompactGridPairs_nonempty L r) (fun p _ ↦ hf p)
  convert h using 1
  funext x
  exact (Finset.sup'_apply (crossoverCompactGridPairs_nonempty L r) f x).symm

theorem crossoverCompactGridModulus_nonneg {k L : ℕ} (r : ℕ) (x : Fin L→G[k]) :
    0≤crossoverCompactGridModulus r x := by
  let f (p : Fin (L+1)×Fin (L+1)) := ginibreUnitaryChordalLength
    (ginibreGroupIntervalProduct x p.1.val p.2.val)
  have h₀ : ((0,0) : Fin (L+1)×Fin (L+1))∈crossoverCompactGridPairs L r :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp⟩
  exact (ginibreUnitaryChordalLength_nonneg _).trans (Finset.le_sup' f h₀)

theorem crossoverCompactGridModulus_le_dyadic {k L : ℕ} (x : Fin L→G[k])
    {d r : ℕ} (hL : L≤2^d) (hr : r≤d) :
    crossoverCompactGridModulus r x≤
      ∑ b∈Finset.range (r+1),2*ginibreDyadicGroupMaximum ginibreUnitaryChordalLength x d b := by
  apply Finset.sup'_le
  intro p hp
  obtain ⟨hab,hLength⟩ := (Finset.mem_filter.mp hp).2
  have hb : p.2.val≤L := Nat.le_of_lt_succ p.2.isLt
  have hOne : ginibreUnitaryChordalLength (1:G[k])=0 := by
    simp [ginibreUnitaryChordalLength,ginibreAngularStepEnergy,ginibreHilbertSchmidtSq_eq_sum]
  exact ginibreGroupIntervalProduct_length_le_dyadic_of_length_le
    ginibreUnitaryChordalLength ginibreUnitaryChordalLength_nonneg hOne ginibreUnitaryChordalLength_mul_le
    x hab hb (hb.trans hL) hr hLength

theorem exists_sum_crossoverDyadicModulusScale_le :
    ∃ C>0,∀ {d r : ℕ},r≤d →
      (∑ b∈Finset.range (r+1),((2:ℝ)^(d-b))^(1/4:ℝ)*Real.sqrt ((2:ℝ)^b))≤
        C*((2:ℝ)^(d-r))^(1/4:ℝ)*Real.sqrt ((2:ℝ)^r) := by
  obtain ⟨K,hK,H⟩ := exists_sum_ginibreDyadicMomentScale_le
  refine ⟨K,hK,?_⟩
  intro d r hr
  have he (b : ℕ) (hb : b∈Finset.range (r+1)) :
      ((2:ℝ)^(d-b))^(1/4:ℝ)*Real.sqrt ((2:ℝ)^b)=
        ((2:ℝ)^(d-r))^(1/4:ℝ)*(((2:ℝ)^(r-b))^(1/4:ℝ)*Real.sqrt ((2:ℝ)^b)) := by
    have hb' : b≤r := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
    rw [show d-b=(d-r)+(r-b) by omega,pow_add,Real.mul_rpow (by positivity) (by positivity),mul_assoc]
  rw [Finset.sum_congr rfl he,← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (H r) (by positivity)).trans_eq (by ring)

set_option maxHeartbeats 7800000 in
theorem exists_eLpNorm_crossoverCompactGridModulus_le (k : ℕ) (hk : 0<k)
    {TMin TMax : ℝ} (hMin : 0<TMin) (hMax : TMin≤TMax) (j : ℕ) (hj : 2≤j) :
    ∃ C>0,∀ {l : ℕ} {τ : ℝ},0<τ → TMin≤(l+1:ℝ)*τ → (l+1:ℝ)*τ≤TMax →
      ∀ {d r : ℕ},l+1≤2^d → r≤d → (2:ℝ)^r*τ≤TMin/2 →
      eLpNorm (crossoverCompactGridModulus (k:=k) (L:=l+1) r) ((2*j:ℕ):ℝ≥0∞)
        (ginibreSpectralHeatBridge k τ l)≤
      ENNReal.ofReal (C*((2:ℝ)^(d-r))^(1/4:ℝ)*Real.sqrt ((2:ℝ)^r*τ)) := by
  obtain ⟨A,hA,H⟩ := exists_lintegral_crossover_compactBridge_interval_energy_le k hk hMin hMax j (by omega)
  obtain ⟨K,hK,Hscale⟩ := exists_sum_crossoverDyadicModulusScale_le
  let B := A^(1/(2*(j:ℝ)))
  have hB : 0<B := by unfold B; positivity
  refine ⟨2*B*K,by positivity,?_⟩
  intro l τ hτ hLow hUp d r hPad hr hSmall
  let ν := ginibreSpectralHeatBridge k τ l
  let I := Finset.range (r+1)
  let p : ℝ≥0∞ := ((2*j:ℕ):ℝ≥0∞)
  have hp : 1≤p := by unfold p; exact_mod_cast (show 1≤2*j by omega)
  let m (b : ℕ) (x : Fin (l+1)→G[k]) := ginibreDyadicGroupMaximum ginibreUnitaryChordalLength x d b
  let f (b : ℕ) (x : Fin (l+1)→G[k]) := 2*m b x
  let q (b : ℕ) := ((2:ℝ)^(d-b))^(1/4:ℝ)*Real.sqrt ((2:ℝ)^b)
  let F : (Fin (l+1)→G[k])→ℝ := ∑ b∈I,f b
  have hPoint (x : Fin (l+1)→G[k]) : crossoverCompactGridModulus r x≤F x := by
    simpa only [F,I,f,m,Finset.sum_apply] using crossoverCompactGridModulus_le_dyadic x hPad hr
  have hPref : eLpNorm (crossoverCompactGridModulus (k:=k) (L:=l+1) r) p ν≤eLpNorm F p ν :=
    eLpNorm_mono_ae_real (measurable_crossoverCompactGridModulus k (l+1) r).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (crossoverCompactGridModulus_nonneg r x)]; exact hPoint x)
  have hm (b : ℕ) (hb : b∈I) : eLpNorm (m b) p ν≤ENNReal.ofReal (B*q b*Real.sqrt τ) := by
    have hb' : b≤r := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
    have hLength : (2:ℝ)^b*τ≤TMin/2 :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hb') hτ.le).trans hSmall
    -- The dyadic moment estimate uses only intervals of this fixed length.
    have hInt := H (l:=l) (τ:=τ) hτ hLow hUp
    exact eLpNorm_ginibreDyadicHeatMaximum_le_of_length k l d b j hτ hA hj
      (fun a e hae he hEq ↦ hInt a e hae he (by rw [hEq,Nat.cast_pow,Nat.cast_ofNat]; exact hLength))
  have hf (b : ℕ) (hb : b∈I) : eLpNorm (f b) p ν≤ENNReal.ofReal (2*(B*q b*Real.sqrt τ)) := by
    have he : f b=m b+m b := by funext x; simp [f,Pi.add_apply,two_mul]
    rw [he]
    refine (eLpNorm_add_le hp).trans ((add_le_add (hm b hb) (hm b hb)).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),two_mul]
  refine hPref.trans ((eLpNorm_sum_le hp).trans ((Finset.sum_le_sum hf).trans ?_))
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have he (b : ℕ) : 2*(B*q b*Real.sqrt τ)=(2*B*Real.sqrt τ)*q b := by ring
  simp_rw [he,← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (Hscale hr) (by positivity : 0≤2*B*Real.sqrt τ)).trans_eq ?_
  rw [Real.sqrt_mul (by positivity)]
  ring

end NHBandPoisson
