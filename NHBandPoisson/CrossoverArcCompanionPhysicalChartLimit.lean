module

public import NHBandPoisson.CrossoverArcCompanionPhysicalChart

/-! Removing the large-increment region from the original Schur density at
microscopic scale, uniformly along bounded spatial profiles and spectral shifts. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal Topology ComplexConjugate

namespace NHBandPoisson

theorem exists_tendsto_pi_mul_crossoverRingArcSpatialCompanionDensity_sub_regular :
    ∃ ρ₀ : ℝ, 0<ρ₀ ∧ ∀ ρ ∈ Ioc 0 ρ₀, ∀ (l k m N : ℕ → ℕ)
      (h : ∀ j,(l j+1)*(1+k j)=N j+1) (hm : ∀ j,1+m j=N j+1)
      (A : (j : ℕ) → Finset (Fin (l j+1))) (a : (j : ℕ) → Fin (l j+1) → ℂ)
      (σ z w : ℕ → ℂ) (b : ℕ → ℂ → ℂ), Tendsto k atTop atTop →
      ∀ {T B R Γ : ℝ}, 0<T → 0≤B → 0≤R → 0≤Γ →
      (∀ᶠ j in atTop,
        let L := ((l j+1:ℕ):ℝ)
        let W := (k j+1:ℝ)
        3≤l j+1 ∧ (A j).Nonempty ∧ L≤T*W ∧ W*L*‖σ j‖^2=1 ∧ (∀ i, ‖a j i‖≤B) ∧
          ‖z j‖≤R ∧ ‖w j‖≤R ∧ ‖Complex.exp (-w j*conj (b j (z j)))‖^2≤Γ) →
      let β (j : ℕ) (i : Fin (l j+1)) := crossoverRingArcSpatialSite (k:=k j) (A j) (a j) (σ j) (z j) (i,0)
      let g (j : ℕ) (i : Fin (l j+1)) := if i∈A j then (1:ℂ) else 0
      let gauge (j : ℕ) := -w j*conj (b j (z j))
      let Y (j : ℕ) := crossoverRingArcSpatialCompanionDensity (h j) (hm j) (A j) (a j) (σ j) (z j) (w j) (b j)
      (∀ᶠ j in atTop,Y j≠⊤) ∧
      Tendsto (fun j ↦ Real.pi*(Y j).toReal - crossoverArcCompanionMarginalMass (k j) (β j) (g j)
        (σ j*w j) (gauge j) (fun i ↦ crossoverPinnedRankOneRegularChart i ρ)) atTop (𝓝 0) := by
  obtain ⟨ε₀,hε₀,H⟩ := exists_tendsto_crossoverArcCompanionDefectSum
  refine ⟨min (2*ε₀) Real.pi,lt_min (by positivity) Real.pi_pos,?_⟩
  intro ρ hρ l k m N h hm A a σ z w b hk T B R Γ hT hB hR hΓ hCtrl β g gauge Y
  let ε := ρ/2
  have hε : ε∈Ioc 0 ε₀ := ⟨half_pos hρ.1,by unfold ε; linarith only [hρ.2.trans (min_le_left _ _)]⟩
  have hCut : 2*ε≤ρ := by unfold ε; linarith
  have hπ : ρ≤Real.pi := hρ.2.trans (min_le_right _ _)
  let t (j : ℕ) := ‖σ j‖*(B+R)
  let v (j : ℕ) := σ j*w j
  have hSrc : ∀ᶠ j in atTop,
      let L := ((l j+1:ℕ):ℝ)
      let W := (k j+1:ℝ)
      3≤l j+1 ∧ L≤T*W ∧ W*L*(t j+‖v j‖)^2≤(B+2*R)^2 ∧ ‖Complex.exp (gauge j)‖^2≤Γ ∧
        (∀ i,‖β j i‖≤t j) ∧ (∀ i,‖g j i‖≤1) := by
    filter_upwards [hCtrl] with j hj
    intro L W
    obtain ⟨hl,_,hLT,hσ,ha,hz,hw,hG⟩ := hj
    have hBound : ‖v j‖≤‖σ j‖*R := by unfold v; rw [norm_mul]; gcongr
    have hsum : t j+‖v j‖≤‖σ j‖*(B+2*R) := by unfold t; linarith only [hBound]
    have ht : 0≤t j := mul_nonneg (norm_nonneg _) (add_nonneg hB hR)
    refine ⟨hl,hLT,?_,hG,?_,?_⟩
    · calc
        _ ≤ W*L*(‖σ j‖*(B+2*R))^2 := by gcongr
        _ = (W*L*‖σ j‖^2)*(B+2*R)^2 := by ring
        _ = _ := by rw [show W*L*‖σ j‖^2=1 from hσ,one_mul]
    · intro i
      change ‖σ j*(a j i+if i∈A j then z j else 0)‖ ≤ ‖σ j‖*(B+R)
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      refine (norm_add_le _ _).trans (add_le_add (ha i) ?_)
      split_ifs
      · exact hz
      · simpa using hR
    · intro i
      unfold g
      split_ifs <;> simp
  obtain ⟨hTop,hLim⟩ := H ε hε l k β g v gauge t hk hT (sq_nonneg _) hΓ hSrc
  have hσ' (j : ℕ) (hj : (k j+1:ℝ)*((l j+1:ℕ):ℝ)*‖σ j‖^2=1) :
      (k j+1:ℝ)*(l j+1:ℝ)*‖σ j‖^2=1 := by simpa using hj
  constructor
  · filter_upwards [hCtrl,hTop] with j hj hF
    rw [show Y j=_ from crossoverRingArcSpatialCompanionDensity_eq_marginalMass hj.1 _ _ (A j)
      hj.2.1 (a j) (σ j) (z j) (w j) (b j) (hσ' j hj.2.2.2.1) hCut hπ hF]
    exact ENNReal.ofReal_ne_top
  · have hBnd := hLim.const_mul (2/3)
    rw [mul_zero] at hBnd
    apply squeeze_zero_norm' _ hBnd
    filter_upwards [hCtrl,hTop] with j hj hF
    exact abs_pi_mul_crossoverRingArcSpatialCompanionDensity_sub_regular_le hj.1 _ _ (A j) hj.2.1
      (a j) (σ j) (z j) (w j) (b j) (hσ' j hj.2.2.2.1) hCut hπ hF

end NHBandPoisson
