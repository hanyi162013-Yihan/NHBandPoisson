module

public import NHBandPoisson.CrossoverArcEulerStability
public import NHBandPoisson.CrossoverArcMeshQuadrature

/-! The mesh error is controlled by left-endpoint quadrature of the
Volterra equation's own integrand. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

theorem norm_crossoverArcEuler_mesh_error_le {A : Type*}
    [NormedRing A] [NormOneClass A] [NormedSpace ℝ A] [IsScalarTower ℝ A A] [CompleteSpace A]
    (C Φ : ℝ→A) (n : ℕ) (U : ℕ→A) {M : ℝ} (hM : 0≤M)
    (hC : ∀ t∈Icc (0:ℝ) 1,‖C t‖≤M)
    (hGi : ∀ t∈Icc (0:ℝ) 1,IntervalIntegrable (fun x ↦ C x*Φ x) volume 0 t)
    (hΦ : ∀ t∈Icc (0:ℝ) 1,Φ t=1+(∫ x in (0:ℝ)..t,C x*Φ x))
    (h₀ : U 0=1)
    (hU : ∀ j<n+1, U (j+1)=(1+(1/(n+1):ℝ) • C (crossoverArcMeshTime n j))*U j) :
    ‖U (n+1)-Φ 1‖≤
      (∑ j ∈ Finset.range (n+1),
        ∫ t in crossoverArcMeshTime n j..crossoverArcMeshTime n (j+1),
          ‖C (crossoverArcMeshTime n j)*Φ (crossoverArcMeshTime n j)-C t*Φ t‖)*Real.exp M := by
  let a := crossoverArcMeshTime n
  let δ : ℝ := 1/(n+1)
  let V (j : ℕ) := Φ (a j)
  let L (j : ℕ) := δ • C (a j)
  let G (t : ℝ) := C t*Φ t
  let E (j : ℕ) := ∫ t in a j..a (j+1),‖G (a j)-G t‖
  have hδ : 0≤δ := by dsimp only [δ]; positivity
  have hInit : U 0=V 0 := by
    change U 0=Φ (crossoverArcMeshTime n 0)
    rw [crossoverArcMeshTime_zero,h₀,hΦ 0 ⟨le_rfl,zero_le_one⟩,intervalIntegral.integral_same,add_zero]
  have hL (j : ℕ) (hj : j<n+1) : ‖L j‖≤δ*M := by
    change ‖δ • C (a j)‖≤δ*M
    rw [norm_smul,Real.norm_of_nonneg hδ]
    exact mul_le_mul_of_nonneg_left (hC _ (crossoverArcMeshTime_mem n hj.le)) hδ
  have hMono (j : ℕ) : a j≤a (j+1) := monotone_crossoverArcMeshTime n (Nat.le_succ j)
  have hE (j : ℕ) : 0≤E j :=
    intervalIntegral.integral_nonneg (hMono j) (fun _ _ ↦ norm_nonneg _)
  have hErr (j : ℕ) (hj : j<n+1) : ‖(1+L j)*V j-V (j+1)‖≤E j := by
    have ha := crossoverArcMeshTime_mem n hj.le
    have hb := crossoverArcMeshTime_mem n hj
    have hI : IntervalIntegrable G volume (a j) (a (j+1)) :=
      (hGi _ ha).symm.trans (hGi _ hb)
    have hStep : Φ (a (j+1))-Φ (a j)=∫ t in a j..a (j+1),G t := by
      rw [hΦ _ ha,hΦ _ hb]
      have h := intervalIntegral.integral_interval_sub_left (hGi _ hb) (hGi _ ha)
      change _ = ∫ t in a j..a (j+1),G t at h
      rw [← h]
      abel
    have hEq : (1+L j)*V j-V (j+1)=∫ t in a j..a (j+1),G (a j)-G t := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const hI,intervalIntegral.integral_const,
        ← hStep]
      change (1+δ • C (a j))*Φ (a j)-Φ (a (j+1)) =
        (crossoverArcMeshTime n (j+1)-crossoverArcMeshTime n j) • G (a j)-
          (Φ (a (j+1))-Φ (a j))
      rw [crossoverArcMeshTime_sub,add_mul,one_mul,smul_mul_assoc]
      change Φ (a j)+δ • G (a j)-Φ (a (j+1))=_
      abel
    rw [hEq]
    exact intervalIntegral.norm_integral_le_integral_norm (hMono j)
  have h := norm_crossoverArcEuler_error_le U V L E (n+1)
    (mul_nonneg hδ hM) hInit hL hU (fun j _ ↦ hE j) hErr
  have hScale : ((n+1:ℕ):ℝ)*(δ*M)=M := by
    rw [Nat.cast_succ]
    dsimp only [δ]
    field_simp
  rw [hScale] at h
  change ‖U (n+1)-Φ (crossoverArcMeshTime n (n+1))‖≤_ at h
  rwa [crossoverArcMeshTime_end] at h

theorem tendsto_crossoverArcEuler_mesh_of_integral {A : Type*}
    [NormedRing A] [NormOneClass A] [NormedSpace ℝ A] [IsScalarTower ℝ A A] [CompleteSpace A]
    [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
    (C Φ : ℝ→A) (U : ℕ→ℕ→A) {M B : ℝ} (hM : 0≤M)
    (hC : ∀ t∈Icc (0:ℝ) 1,‖C t‖≤M)
    (hGi : ∀ t∈Icc (0:ℝ) 1,IntervalIntegrable (fun x ↦ C x*Φ x) volume 0 t)
    (hGm : Measurable (fun x ↦ C x*Φ x))
    (hGB : ∀ t∈Icc (0:ℝ) 1,‖C t*Φ t‖≤B)
    (hGc : ∀ᵐ t ∂(volume:Measure ℝ).restrict (Ioc 0 1),ContinuousAt (fun x ↦ C x*Φ x) t)
    (hΦ : ∀ t∈Icc (0:ℝ) 1,Φ t=1+(∫ x in (0:ℝ)..t,C x*Φ x))
    (h₀ : ∀ n, U n 0=1)
    (hU : ∀ n, ∀ j<n+1, U n (j+1)=(1+(1/(n+1):ℝ) • C (crossoverArcMeshTime n j))*U n j) :
    Tendsto (fun n ↦ U n (n+1)) atTop (𝓝 (Φ 1)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  let G (t : ℝ) := C t*Φ t
  have hLim := (tendsto_integral_crossoverArcMeshSampleError G hGm hGB hGc).mul_const (Real.exp M)
  simp only [zero_mul] at hLim
  refine squeeze_zero (fun _ ↦ norm_nonneg _) ?_ hLim
  intro n
  have h := norm_crossoverArcEuler_mesh_error_le C Φ n (U n) hM hC hGi hΦ (h₀ n) (hU n)
  change ‖U n (n+1)-Φ 1‖≤
    (∑ j ∈ Finset.range (n+1),∫ t in crossoverArcMeshTime n j..crossoverArcMeshTime n (j+1),
      ‖G (crossoverArcMeshTime n j)-G t‖)*Real.exp M at h
  rwa [crossoverArcMeshSampleError_sum_eq_integral G hGm hGB n] at h

end NHBandPoisson
