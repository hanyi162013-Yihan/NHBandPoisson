module

public import NHBandPoisson.PoissonMarkDisk

/-! Uniform control of the discarded path-end rows, including the
rounding in the depth of the core. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson

theorem poissonPathRim_card_le (W L l : ℕ) :
    (poissonPathCore W L l)ᶜ.card≤6*poissonCoreDepth W L*W := by
  let d := poissonCoreDepth W L
  let S := (poissonPathCore W L l)ᶜ
  have hS (i : S) : i.val.1.val<3*d ∨ l ≤ i.val.1.val+3*d := by
    have h := i.property
    simp only [S,poissonPathCore,Finset.mem_compl,Finset.mem_filter,Finset.mem_univ,true_and] at h
    unfold d
    omega
  let f (i : S) : Fin (6*d) × Fin W :=
    (⟨if i.val.1.val<3*d then i.val.1.val else 3*d+(l-1-i.val.1.val),
      by have := hS i; split_ifs <;> omega⟩, i.val.2)
  have hf : Function.Injective f := by
    intro i j he
    apply Subtype.ext
    apply Prod.ext
    · apply Fin.ext
      have h := congrArg (fun p : Fin (6*d) × Fin W ↦ p.1.val) he
      simp only [f] at h
      split_ifs at h <;> omega
    · exact congrArg (fun p : Fin (6*d) × Fin W ↦ p.2) he
  have h := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin] using h

theorem poissonPathRim_card_fraction {W L l : ℕ} (hW : 1≤W) (hl : 1≤l)
    (hb : 2≤poissonAspectRoot W L) (hlen : poissonNearBlocks W L≤l)
    {κ : ℝ} (hκ : 24/Real.sqrt (poissonAspectRoot W L)≤κ) :
    ((poissonPathCore W L l)ᶜ.card:ℝ)≤κ*((W*l:ℕ):ℝ) := by
  have hl' : (0:ℝ)<l := by exact_mod_cast (show 0<l from hl)
  have h := (div_le_iff₀ hl').mp ((poissonNear_rim_fraction hW hb hlen).trans hκ)
  refine (Nat.cast_le.mpr (poissonPathRim_card_le W L l)).trans ?_
  push_cast
  exact (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg W)).trans_eq (by ring)

theorem exists_poisson_mark_thresholds {ε C : ℝ} (hε : 0<ε) (hC : 0≤C) :
    ∃ a>0,∃ κ>0,∃ η>0,a*C+2/a*κ*(1/Real.pi)+2*η≤ε := by
  let a := ε/(3*(C+1))
  have ha : 0<a := by unfold a; positivity
  refine ⟨a,ha,ε*a*Real.pi/6,by positivity,ε/6,by positivity,?_⟩
  have h₁ : a*(C+1)=ε/3 := by unfold a; field_simp
  have h₂ : 2/a*(ε*a*Real.pi/6)*(1/Real.pi)=ε/3 := by field_simp; ring
  linarith

/-- The disk-integrated derivative tail from the second assertion in (7.3).
The normalization is by the expected area scale m times the disk area.
All widths and lengths in the short-path regime are included. -/
def PoissonOpenDerivativeTail : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ η>0,∃ b>0,∃ W₀ : ℕ,∀ W l : ℕ,W₀≤W → 1≤W → W≤l → l≤W^2 →
    ∀ z : ℂ,∀ r>0,ball z r⊆bulk δ →
      (∫⁻ p in openSpectralDiskEvent z r,poissonDerivativeShare p b
        ∂openSpectralCountingLaw W l)≤ENNReal.ofReal (η*((W*l:ℕ):ℝ))*volume (ball z r)

theorem poisson_mark_area_le {W L : ℕ} {E t a R : ℝ} (hE : 0≤E) (ht : 0<t)
    (hR : 0<R) (ha : 0<a) (hN : a*((W*L:ℕ):ℝ)≤t^2) (z : ℂ) :
    ENNReal.ofReal (E*((W*L:ℕ):ℝ))*volume (ball z (R/t))≤ENNReal.ofReal (E*(Real.pi*R^2/a)) := by
  rw [complexVolume_ball_eq_ofReal z (div_nonneg hR.le ht.le),← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [div_pow,← mul_div_assoc,← mul_div_assoc,← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) ha).mpr
  exact (show E*((W*L:ℕ):ℝ)*(Real.pi*R^2)*a =
    E*(Real.pi*R^2)*(a*((W*L:ℕ):ℝ)) by ring).le.trans
      (mul_le_mul_of_nonneg_left hN (by positivity))

end NHBandPoisson
