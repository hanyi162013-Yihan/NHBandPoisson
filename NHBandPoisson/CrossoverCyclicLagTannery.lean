module

public import NHBandPoisson.CyclicBlockGeometry
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Finite cyclic sums with a uniform geometric envelope
converge to the sum over integer lags. -/

@[expose] public noncomputable section

open Filter
open scoped BigOperators Topology Fin.IntCast Fin.NatCast Fin.CommRing

namespace NHBandPoisson

variable {L : ℕ} [NeZero L]

def crossoverCyclicLagRepresentative (i : Fin L) : ℤ :=
  ((ZMod.finEquiv L) i).valMinAbs

theorem crossoverCyclicLagRepresentative_cast (i : Fin L) :
    (Int.cast (crossoverCyclicLagRepresentative i):Fin L)=i := by
  apply (ZMod.finEquiv L).injective
  rw [map_intCast]
  exact ZMod.coe_valMinAbs _

theorem crossoverCyclicLagRepresentative_natAbs (i : Fin L) :
    (crossoverCyclicLagRepresentative i).natAbs=cyclicBlockDistance i 0 := by
  rw [cyclicBlockDistance_comm]
  simp only [crossoverCyclicLagRepresentative,cyclicBlockDistance,sub_zero]

theorem crossoverCyclicLagRepresentative_cast_eq_of_small (k : ℤ) (hk : 2*k.natAbs<L) :
    crossoverCyclicLagRepresentative (Int.cast k:Fin L)=k := by
  unfold crossoverCyclicLagRepresentative
  apply (ZMod.valMinAbs_spec _ _).mpr
  refine ⟨map_intCast _ _,?_,?_⟩ <;> omega

private def crossoverCyclicLagExtension {G : Type*} [Zero G] (f : Fin L → G) (k : ℤ) : G :=
  if crossoverCyclicLagRepresentative (Int.cast k:Fin L)=k then f (Int.cast k) else 0

private theorem tsum_crossoverCyclicLagExtension {G : Type*} [NormedAddCommGroup G]
    (f : Fin L → G) : (∑' k : ℤ, crossoverCyclicLagExtension f k)=∑ i, f i := by
  let e : Fin L → ℤ := crossoverCyclicLagRepresentative
  have he : Function.Injective e := fun _ _ h ↦ by
    simpa only [e,crossoverCyclicLagRepresentative_cast] using congrArg (Int.cast : ℤ → Fin L) h
  let S := Finset.univ.image e
  have h₀ (k : ℤ) (hk : k∉S) : crossoverCyclicLagExtension f k=0 := by
    have hn : e (Int.cast k)≠k := fun heq ↦ hk (Finset.mem_image.mpr ⟨Int.cast k,Finset.mem_univ _,heq⟩)
    simp only [crossoverCyclicLagExtension,show crossoverCyclicLagRepresentative (Int.cast k:Fin L)≠k from hn,
      ite_false]
  rw [tsum_eq_sum h₀,Finset.sum_image (fun _ _ _ _ h ↦ he h)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [e,crossoverCyclicLagExtension,crossoverCyclicLagRepresentative_cast,ite_true]

theorem summable_crossoverCyclicLagGeometric {r : ℝ} (h₀ : 0≤r) (h₁ : r<1) :
    Summable (fun k : ℤ ↦ r^k.natAbs) := by
  apply summable_int_iff_summable_nat_and_neg.mpr
  constructor <;> simpa only [Int.natAbs_natCast,Int.natAbs_neg] using summable_geometric_of_lt_one h₀ h₁

theorem tendsto_crossoverCyclicLagSum {G : Type*} [NormedAddCommGroup G] [CompleteSpace G]
    (l : ℕ → ℕ) (hl : Tendsto l atTop atTop)
    (f : (n : ℕ) → Fin (l n+1) → G) (g : ℤ → G)
    {C r : ℝ} (hC : 0≤C) (hr₀ : 0≤r) (hr₁ : r<1)
    (hBound : ∀ᶠ n in atTop, ∀ i, ‖f n i‖≤C*r^(cyclicBlockDistance i 0))
    (hLim : ∀ k : ℤ, Tendsto (fun n ↦ f n (Int.cast k)) atTop (𝓝 (g k))) :
    Tendsto (fun n ↦ ∑ i, f n i) atTop (𝓝 (∑' k, g k)) := by
  let F (n : ℕ) := crossoverCyclicLagExtension (f n)
  have hF (k : ℤ) : Tendsto (fun n ↦ F n k) atTop (𝓝 (g k)) := by
    refine (hLim k).congr' ?_
    filter_upwards [(tendsto_atTop.1 hl) (2*k.natAbs)] with n hn
    have h : 2*k.natAbs<l n+1 := by omega
    simp only [F,crossoverCyclicLagExtension,crossoverCyclicLagRepresentative_cast_eq_of_small k h,ite_true]
  have hB : ∀ᶠ n in atTop, ∀ k, ‖F n k‖≤C*r^k.natAbs := by
    filter_upwards [hBound] with n hn k
    unfold F crossoverCyclicLagExtension
    split_ifs with hk
    · have hd := crossoverCyclicLagRepresentative_natAbs (Int.cast k : Fin (l n+1))
      rw [hk] at hd
      rw [hd]
      exact hn _
    · rw [norm_zero]
      positivity
  exact (tendsto_tsum_of_dominated_convergence ((summable_crossoverCyclicLagGeometric hr₀ hr₁).mul_left C)
    hF hB).congr (fun n ↦ tsum_crossoverCyclicLagExtension (f n))

end NHBandPoisson
