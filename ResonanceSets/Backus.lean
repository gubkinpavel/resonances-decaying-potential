module

public import ResonanceSets.Main
public import ResonanceSets.FiniteConverse

/-!
# Backus' conjecture is false

There is a potential of unbounded support whose Jost function has no zeros.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set

namespace ResonanceSets

variable {V : ℝ → ℝ}

theorem not_ae_zero (hc : Continuous V) (h0 : V ≠ 0) : ¬ ∀ᵐ x : ℝ, V x = 0 := fun h =>
  h0 ((Continuous.ae_eq_iff_eq volume hc continuous_const).1 h)

theorem low_zero : InLowerHalfPlane (0 : ℂ → ℕ) := fun _ h => absurd rfl h

theorem adm_zero : Admissible (0 : ℂ → ℕ) := ⟨fun _ => rfl, fun N => by simp⟩

/-- A variant of **Corollary 1.3** with an empty resonance set. -/
theorem exists_no_zeros_main :
    ∃ V : ℝ → ℝ, Continuous V ∧ SuperexpDecreasing V ∧ NoEigenvalues V ∧
      (∀ k : ℂ, jostFunction V k ≠ 0) ∧ ¬ EssCompactSupport V := by
  obtain ⟨c₀, W, -, h⟩ := exists_potentials (K := ∅) (ε := -1) low_zero adm_zero (by simp)
    (Or.inr rfl) (parity_empty 0 (-1))
  obtain ⟨h1, h2, h3, h4, h5⟩ := h c₀ self_mem_Ici
  rw [addEigen_empty] at h4
  have hz : ∀ k, resonanceMult (W c₀) k = 0 := fun k => by simpa using h4 k
  refine ⟨W c₀, h2, h3, noEigenvalues_of_resonanceSet h3 low_zero h4, fun k => ?_,
    not_compact_of_finite h3 (by simp [hz]) (not_ae_zero h2 h1)⟩
  rcases eq_or_ne k 0 with rfl | hk
  · exact fun h6 => absurd (h5.1 h6) (by decide)
  · have := hz k
    rw [resonanceMult, ite_eq_right hk, jostFunction_eq h3.em,
      ((differentiable_wJ h3.em.ofReal).analyticAt k).analyticOrderAt_eq_zero] at this
    rwa [jostFunction_eq h3.em]

theorem not_backus_main : ¬ BackusConjecture := fun h => by
  obtain ⟨V, -, h1, -, h2, h3⟩ := exists_no_zeros_main
  refine h3 ((h V h1).1 ?_)
  have : (fun k : ℂ => ((resonanceMult V k).toNat : ℝ) * (-k.im / ‖k‖ ^ 2)) = 0 := by
    funext k
    have h4 : resonanceMult V k = 0 := by
      rw [resonanceMult]
      split_ifs with hk
      · rfl
      · have h5 := h2 k
        rw [jostFunction_eq h1.em] at h5 ⊢
        exact ((differentiable_wJ h1.em.ofReal).analyticAt k).analyticOrderAt_eq_zero.2 h5
    simp [h4]
  rw [this]; exact summable_zero

end ResonanceSets
