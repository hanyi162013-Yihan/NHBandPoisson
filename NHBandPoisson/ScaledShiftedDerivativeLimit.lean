module

public import Mathlib.Topology.MetricSpace.UniformConvergence
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A uniform expansion with a controlled derivative and an asymptotically
vanishing shift gives a uniform scaled error profile. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson

theorem tendstoUniformly_scaled_of_shifted_derivative
    (p : ℕ) {F : ℕ → ℝ → ℝ} {J u : ℝ → ℝ} {m c R : ℕ → ℝ} {B K a : ℝ}
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hm : Tendsto m atTop (𝓝 0))
    (hM : ∀ᶠ N in atTop, 0 ≤ m N)
    (hc : Tendsto (fun N : ℕ ↦ (N:ℝ)^p*c N) atTop (𝓝 a))
    (hR : Tendsto (fun N : ℕ ↦ (N:ℝ)^p*R N) atTop (𝓝 0))
    (hJ : ∀ x y, |J x-J y| ≤ K*|x-y|)
    (hApprox : ∀ᶠ N in atTop, ∃ JN : ℝ → ℝ, (∀ t, |JN t| ≤ B) ∧
      (∀ t, |JN t-J t| ≤ K*m N) ∧
      ∀ x, |F N x-c N*JN (u x-m N)| ≤ R N) :
    TendstoUniformly (fun (N : ℕ) x ↦ (N:ℝ)^p*F N x) (fun x ↦ a*J (u x)) atTop := by
  let A (N : ℕ) := (N:ℝ)^p*c N
  let E (N : ℕ) := (N:ℝ)^p*R N+|A N-a| * B+|a| *(2*K*m N)
  have hE : Tendsto E atTop (𝓝 0) := by
    have h₁ := (hc.sub_const a).abs.mul_const B
    have h₂ := (hm.const_mul (2*K)).const_mul |a|
    simpa only [E,A,sub_self,abs_zero,zero_mul,mul_zero,add_zero] using (hR.add h₁).add h₂
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [hApprox,hM,hE.eventually (gt_mem_nhds hε)] with N hN hm₀ hSmall x
  obtain ⟨JN,hBN,hLimit,hF⟩ := hN
  let t := u x-m N
  have h1 : |(N:ℝ)^p*(F N x-c N*JN t)| ≤ (N:ℝ)^p*R N := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)^p)]
    exact mul_le_mul_of_nonneg_left (hF x) (by positivity)
  have h2 : |(A N-a)*JN t| ≤ |A N-a| * B := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hBN t) (abs_nonneg _)
  have h3 : |a*(JN t-J (u x))| ≤ |a| *(2*K*m N) := by
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have ht : |t-u x| = m N := by
      rw [show t-u x = -m N by unfold t; ring,abs_neg,abs_of_nonneg hm₀]
    have h := hJ t (u x)
    rw [ht] at h
    exact (abs_sub_le _ (J t) _).trans ((add_le_add (hLimit t) h).trans_eq (by ring))
  rw [Real.dist_eq,abs_sub_comm]
  have he : (N:ℝ)^p*F N x-a*J (u x) =
      (N:ℝ)^p*(F N x-c N*JN t)+(A N-a)*JN t+a*(JN t-J (u x)) := by
    unfold A
    ring
  rw [he]
  exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)).trans_lt hSmall

end NHBandPoisson
