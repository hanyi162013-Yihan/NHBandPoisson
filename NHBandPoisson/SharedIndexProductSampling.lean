module

public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Constructions.Pi

/-! Sampling from a product with repeated indices depends on the
partition of those indices. The partition can be represented on the
finite set of readouts, independently of the original number of blocks. -/

@[expose] public section

noncomputable section

open Function MeasureTheory Set

namespace NHBandPoisson

def sharedIndexRepresentative {I J : Type*} (b : I → J) : I → I :=
  surjInv (rangeFactorization_surjective (f := b)) ∘ rangeFactorization b

theorem sharedIndexRepresentative_apply_eq_iff {I J : Type*} (b : I → J) (i j : I) :
    sharedIndexRepresentative b i = sharedIndexRepresentative b j ↔ b i = b j := by
  change surjInv rangeFactorization_surjective (rangeFactorization b i) =
    surjInv rangeFactorization_surjective (rangeFactorization b j) ↔ _
  rw [(rightInverse_surjInv (rangeFactorization_surjective (f := b))).injective.eq_iff,
    Subtype.ext_iff]
  rfl

theorem map_pi_sharedIndexRepresentative {I J H : Type*} [Fintype I] [Fintype J] [MeasurableSpace H]
    (μ : Measure H) [IsProbabilityMeasure μ] (b : I → J) :
    (Measure.pi (fun _ : J ↦ μ)).map (fun u i ↦ u (b i)) =
      (Measure.pi (fun _ : I ↦ μ)).map (fun u i ↦ u (sharedIndexRepresentative b i)) := by
  let K := Set.range b
  let r := rangeFactorization b
  let c : K → I := surjInv (rangeFactorization_surjective (f := b))
  let v : K → J := Subtype.val
  let S (u : K → H) (i : I) := u (r i)
  let RI (u : I → H) (k : K) := u (c k)
  let RJ (u : J → H) (k : K) := u (v k)
  classical
  let : Fintype K := Fintype.ofFinite K
  have hc : Injective c := (rightInverse_surjInv (rangeFactorization_surjective (f := b))).injective
  have hRI : Measurable RI := measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (c k)
  have hRJ : Measurable RJ := measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (v k)
  have hS : Measurable S := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (r i)
  have hMI : (Measure.pi (fun _ : I ↦ μ)).map RI = Measure.pi (fun _ : K ↦ μ) := by
    change (Measure.pi (fun _ : I ↦ μ)).map (fun u k ↦ u (c k)) = _
    rw [← Measure.infinitePi_eq_pi, Measure.map_infinitePi_infinitePi_of_inj hc, Measure.infinitePi_eq_pi]
  have hMJ : (Measure.pi (fun _ : J ↦ μ)).map RJ = Measure.pi (fun _ : K ↦ μ) := by
    change (Measure.pi (fun _ : J ↦ μ)).map (fun u k ↦ u (v k)) = _
    rw [← Measure.infinitePi_eq_pi, Measure.map_infinitePi_infinitePi_of_inj Subtype.val_injective,
      Measure.infinitePi_eq_pi]
  change (Measure.pi (fun _ : J ↦ μ)).map (S ∘ RJ) = (Measure.pi (fun _ : I ↦ μ)).map (S ∘ RI)
  rw [← Measure.map_map hS hRJ, ← Measure.map_map hS hRI, hMI, hMJ]

end NHBandPoisson
