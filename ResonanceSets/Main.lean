module

public import ResonanceSets.Data
public import ResonanceSets.Inverse
public import ResonanceSets.Basic
public import ResonanceSets.Necessity

/-!
# Potentials with prescribed resonances

Existence parts of Theorems 1.1 and 8.1.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open Filter Topology Complex Set

namespace ResonanceSets

variable {S : ℂ → ℕ} {K : Finset ℝ} {t₀ T : ℝ} {A h a : ℂ → ℂ} {ε : ℤ}

/-- The factor `ω` in the exceptional (`ε = 1`) and in the generic (`ε = -1`) case. -/
theorem exists_omE (hA : Cut t₀ T A h a) (hε : ε = 1 ∨ ε = -1) :
    ∃ ω M : ℂ → ℂ, OmE T ω M ∧ (ω 0 = 0 ↔ ε = 1) ∧
      ∀ y : ℝ, 0 < y → 0 < (ε : ℝ) * (ω (-(y * I))).re := by
  rcases hε with rfl | rfl
  · refine ⟨_, _, omE_zero hA.T_pos.le, by simp, fun y hy => ?_⟩
    rw [show 2 * I * -((y : ℂ) * I) = ((2 * y : ℝ) : ℂ) by
      push_cast; linear_combination -2 * y * I_sq, ofReal_re]
    push_cast; linarith
  · refine ⟨_, _, omE_one hA, by simp, fun y hy => ?_⟩
    have e : -I * -((y : ℂ) * I) = ((-y : ℝ) : ℂ) := by push_cast; linear_combination y * I_sq
    have hr : conj (h ((-y : ℝ) : ℂ)) = h ((-y : ℝ) : ℂ) := by rw [← hA.sym, conj_ofReal]
    rw [e, ← conj_eq_iff_re.1 hr, ← ofReal_neg, ← ofReal_exp,
      show (-2 : ℂ) = ((-2 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_mul, ofReal_re]
    have := Real.exp_pos (-(h ((-y : ℝ) : ℂ)).re)
    rw [Int.cast_neg, Int.cast_one]
    linarith

theorem bJ_cpx_zero (k : ℂ) : bJ (cpx 0) k = 0 := by
  have : refl (cpx 0) = cpx 0 := by ext; simp [refl]
  simp only [bJ, wr, fM, fM', fP, fP', this, jostA_zero, jostJ_zero]
  simp

/-- The potential obtained from the construction has all the required properties. -/
theorem Built.potential {P ω M Q : ℂ → ℂ} {c : ℝ} {w b D B : ℂ → ℂ}
    (h : Built S K P ω M Q c w b D B) (hS : InLowerHalfPlane S) (hpos : ∀ κ ∈ K, 0 < κ)
    (hω : ω 0 = 0 ↔ ε = 1) {U : ℝ → ℝ} (hU : SuperexpDecreasing U) (hw : wJ (cpx U) = w)
    (hb : bJ (cpx U) = b) :
    U ≠ 0 ∧ HasResonanceSet U (addEigen S K) ∧ (jostFunction U 0 = 0 ↔ ε = 1) := by
  refine ⟨?_, (hasResonanceSet_iff hU.em).2 ⟨?_, fun k hk => by rw [hw]; exact h.order k hk⟩, ?_⟩
  · rintro rfl
    exact h.ne (by rw [← hb]; exact bJ_cpx_zero 1)
  · have h1 : S 0 = 0 := by by_contra h1; have := hS 0 h1; simp at this
    have h2 : (0 : ℝ) ∉ K := fun h2 => lt_irrefl _ (hpos 0 h2)
    simp [addEigen, h1, h2]
  · rw [jostFunction_eq hU.em, hw, h.zero, hω]

/-- A one-parameter family of potentials with the given zeros. -/
theorem exists_potentials (hS : InLowerHalfPlane S) (hA : Admissible S) (hpos : ∀ κ ∈ K, 0 < κ)
    (hε : ε = 1 ∨ ε = -1) (hp : ParityCondition S K ε) :
    ∃ (c₀ : ℝ) (V : ℝ → ℝ → ℝ), InjOn V (Ici c₀) ∧ ∀ c ∈ Ici c₀, V c ≠ 0 ∧ Continuous (V c) ∧
      SuperexpDecreasing (V c) ∧ HasResonanceSet (V c) (addEigen S K) ∧
      (jostFunction (V c) 0 = 0 ↔ ε = 1) := by
  obtain ⟨t₀, A, h, a, hCut⟩ := exists_cut one_pos
  obtain ⟨ω, M, hω, hω0, hωs⟩ := exists_omE hCut hε
  obtain ⟨τ, hτ⟩ := exists_scale (addLow_low hS hpos) (addLow_adm (K := K) hA)
  obtain ⟨Q, θ, hQ⟩ := exists_QF (β := 1 / 6) (by norm_num)
  obtain ⟨c₀, -, hc⟩ := exists_built hCut hτ hS hpos hω hQ hωs hp
  have hex : ∀ c : ℝ, ∃ U : ℝ → ℝ, c₀ ≤ c → ∃ w b D B : ℂ → ℂ,
      Built S K (prodP A τ (addLow S K)) ω M Q c w b D B ∧ Continuous U ∧ SuperexpDecreasing U ∧
        wJ (cpx U) = w ∧ bJ (cpx U) = b := fun c => by
    by_cases hcc : c₀ ≤ c
    · obtain ⟨w, b, D, B, hB⟩ := hc c hcc
      obtain ⟨U, h1, h2, h3, h4, -⟩ := hB.data.exists_potential hB.decay
      exact ⟨U, fun _ => ⟨w, b, D, B, hB, h1, h2, h3, h4⟩⟩
    · exact ⟨0, fun h => absurd h hcc⟩
  choose V hV using hex
  refine ⟨c₀, V, fun c hc c' hc' e => ?_, fun c hc => ?_⟩
  · obtain ⟨w, b, D, B, h1, -, -, h2, -⟩ := hV c hc
    obtain ⟨w', b', D', B', h1', -, -, h2', -⟩ := hV c' hc'
    have e1 := h1.prod_one
    have e2 := h1'.prod_one
    rw [← h2, e, h2', e2] at e1
    have hP : Num (prodP A τ (addLow S K)) := num_phi hCut hτ
    have n1 : ω 1 * ω (-1) ≠ 0 := fun h => by
      have := hω.prod 1
      rw [h, zero_mul] at this; norm_num at this
    have n2 : prodP A τ (addLow S K) 1 ≠ 0 := fun h => by
      have := hP.pos 1; simp [h] at this
    have e3 := mul_left_cancel₀ (mul_ne_zero n1 n2) e1
    have hq := real_of_even hQ.even hQ.sym 1
    rw [ofReal_one] at hq
    rw [← hq] at e3
    have e4 : Real.exp (c' * (Q 1).re ^ 6) = Real.exp (c * (Q 1).re ^ 6) := by exact_mod_cast e3
    obtain ⟨c₁, hc₁, h3⟩ := hQ.real
    have h4 := h3 1
    rw [ofReal_one] at h4
    have hq0 : 0 < (Q 1).re := by nlinarith
    exact (mul_right_cancel₀ (pow_ne_zero 6 hq0.ne') (Real.exp_injective e4)).symm
  · obtain ⟨w, b, D, B, h1, h2, h3, h4, h5⟩ := hV c hc
    obtain ⟨h6, h7, h8⟩ := h1.potential hS hpos hω0 h3 h4 h5
    exact ⟨h6, h2, h3, h7, h8⟩

theorem not_countable_of_injOn {V : ℝ → ℝ → ℝ} {c₀ : ℝ} (h : InjOn V (Ici c₀)) {X : Set (ℝ → ℝ)}
    (hX : ∀ c ∈ Ici c₀, V c ∈ X) : ¬ X.Countable := fun hc => by
  have h1 : (Ici c₀).Countable := MapsTo.countable_of_injOn hX h hc
  have h2 := Cardinal.mk_Ici_real c₀
  have h3 := Cardinal.le_aleph0_iff_set_countable.2 h1
  rw [h2] at h3
  exact absurd h3 (not_le.2 Cardinal.aleph0_lt_continuum)

/-- **Theorem 8.1**, second part. -/
theorem uncountable_eigen_main (hS : InLowerHalfPlane S) (hA : Admissible S)
    (hpos : ∀ κ ∈ K, 0 < κ) (hε : ε = 1 ∨ ε = -1) (hp : ParityCondition S K ε) :
    ¬ {V : ℝ → ℝ | V ≠ 0 ∧ Continuous V ∧ SuperexpDecreasing V ∧
        HasResonanceSet V (addEigen S K) ∧ (jostFunction V 0 = 0 ↔ ε = 1)}.Countable := by
  obtain ⟨c₀, V, h1, h2⟩ := exists_potentials hS hA hpos hε hp
  exact not_countable_of_injOn h1 h2

theorem addEigen_empty (S : ℂ → ℕ) : addEigen S ∅ = S := by
  funext z; simp [addEigen]

theorem parity_empty (S : ℂ → ℕ) (ε : ℤ) : ParityCondition S ∅ ε := fun κ h => by simp at h

theorem noEigenvalues_of_resonanceSet {V : ℝ → ℝ} (hV : SuperexpDecreasing V)
    (hS : InLowerHalfPlane S) (h : HasResonanceSet V S) : NoEigenvalues V := by
  rw [noEigenvalues_iff hV.em]
  intro k hk h0
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk
  have h1 := ((hasResonanceSet_iff hV.em).1 h).2 k hk0
  have h2 : S k = 0 := by by_contra h2; linarith [hS k h2]
  rw [h2, Nat.cast_zero,
    ((differentiable_wJ hV.em.ofReal).analyticAt k).analyticOrderAt_eq_zero] at h1
  exact h1 h0

/-- **Theorem 1.1**, second part. -/
theorem uncountable_main (hS : InLowerHalfPlane S) (hA : Admissible S) (hε : ε = 1 ∨ ε = -1) :
    ¬ {V : ℝ → ℝ | V ≠ 0 ∧ Continuous V ∧ SuperexpDecreasing V ∧ NoEigenvalues V ∧
        HasResonanceSet V S ∧ (jostFunction V 0 = 0 ↔ ε = 1)}.Countable := by
  obtain ⟨c₀, V, h1, h2⟩ := exists_potentials (K := ∅) hS hA (by simp) hε (parity_empty S ε)
  refine not_countable_of_injOn h1 fun c hc => ?_
  obtain ⟨h3, h4, h5, h6, h7⟩ := h2 c hc
  rw [addEigen_empty] at h6
  exact ⟨h3, h4, h5, noEigenvalues_of_resonanceSet h5 hS h6, h6, h7⟩

/-- **Theorem 1.1**, first part. -/
theorem resonanceSet_iff_main (hS : InLowerHalfPlane S) :
    (∃ V : ℝ → ℝ, SuperexpDecreasing V ∧ NoEigenvalues V ∧ HasResonanceSet V S) ↔
      Admissible S := by
  refine ⟨fun ⟨V, h1, _, h2⟩ => h2.admissible h1.em, fun hA => ?_⟩
  obtain ⟨c₀, V, -, h2⟩ := exists_potentials (K := ∅) hS hA (by simp) (Or.inl rfl)
    (parity_empty S 1)
  obtain ⟨-, -, h5, h6, -⟩ := h2 c₀ self_mem_Ici
  rw [addEigen_empty] at h6
  exact ⟨V c₀, h5, noEigenvalues_of_resonanceSet h5 hS h6, h6⟩

end ResonanceSets
