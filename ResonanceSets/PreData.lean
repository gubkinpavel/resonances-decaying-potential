module

public import ResonanceSets.Factor
public import ResonanceSets.FactorProblem

/-!
# Scattering data without eigenvalues from the factorization

From the factors `D`, `B` and an entire function `ω` with `ω(k)ω(-k)M(k) = 4k²` we get
`w₀(k) = ω(k)D(k)` and `b₀(k) = ω(-k)B(k)` with `w₀(k)w₀(-k) - b₀(k)b₀(-k) = 4k²`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open Filter Topology Complex Set

namespace ResonanceSets

/-- The function `ω`, which replaces `2ik` in the closed upper half-plane. -/
structure Om (ω M : ℂ → ℂ) : Prop where
  dω : Differentiable ℂ ω
  sω : ∀ k, ω (-conj k) = conj (ω k)
  prod : ∀ k, ω k * ω (-k) * M k = 4 * k ^ 2
  ne : ∀ k : ℂ, 0 < k.im → ω k ≠ 0
  neg : ∀ y : ℝ, 0 < y → (ω (y * I)).re < 0
  asym : ∃ C : ℝ, ∀ k : ℂ, 0 ≤ k.im → ‖ω k - 2 * I * k‖ ≤ C
  strip : ∀ Y : ℝ, ∃ C : ℝ, ∀ k : ℂ, |k.im| ≤ Y → ‖ω k‖ ≤ C * (1 + ‖k‖)
  zero : ω 0 = 0 ∨ M 0 = 0

/-- Scattering data without zeros in the upper half-plane. -/
structure Pre (w b : ℂ → ℂ) : Prop where
  dw : Differentiable ℂ w
  db : Differentiable ℂ b
  unit : ∀ k, w k * w (-k) - b k * b (-k) = 4 * k ^ 2
  symw : ∀ k, w (-conj k) = conj (w k)
  symb : ∀ k, b (-conj k) = conj (b k)
  zero : b 0 = w 0
  ne : ∀ k : ℂ, 0 < k.im → w k ≠ 0
  negw : ∀ y : ℝ, 0 < y → (w (y * I)).re < 0
  negb : ∀ y : ℝ, 0 < y → (b (-(y * I))).re < 0
  asym : ∃ C : ℝ, ∀ k : ℂ, 0 ≤ k.im → ‖w k - 2 * I * k‖ ≤ C
  decay : StripDecay b

variable {G M D B ω : ℂ → ℂ}

theorem mul_re_of_sym {f g : ℂ → ℂ} (hf : ∀ k, f (-conj k) = conj (f k))
    (hg : ∀ k, g (-conj k) = conj (g k)) (y y' : ℝ) :
    (f (y * I) * g (y' * I)).re = (f (y * I)).re * (g (y' * I)).re := by
  rw [← real_of_sym hf y, ← real_of_sym hg y', ← ofReal_mul, ofReal_re, ofReal_re, ofReal_re]

theorem DB.pre (h : DB G M D B) (hω : Om ω M)
    (hdec : ∀ Y : ℝ, ∃ C : ℝ, ∀ k : ℂ, |k.im| ≤ Y → ‖G k - M k‖ ≤ C * ((1 + ‖k‖) ^ 12)⁻¹) :
    Pre (fun k => ω k * D k) fun k => ω (-k) * B k := by
  have sω' : ∀ k, (fun k => ω (-k)) (-conj k) = conj ((fun k => ω (-k)) k) := fun k => by
    have := hω.sω (-k); simpa using this
  refine ⟨hω.dω.mul h.dD, (hω.dω.comp differentiable_neg).mul h.dB, fun k => ?_, fun k => ?_,
    fun k => ?_, ?_, fun k hk => ?_, fun y hy => ?_, fun y hy => ?_, ?_, fun Y => ?_⟩
  · have h1 := h.hD k; have h2 := h.hB k; have h3 := hω.prod k
    simp only [neg_neg]
    linear_combination ω k * ω (-k) * h1 - ω k * ω (-k) * h2 + h3
  · simp only [hω.sω, h.sD, map_mul]
  · have := sω' k; simp only at this ⊢; rw [this, h.sB, map_mul]
  · simp only [neg_zero]
    rcases hω.zero with h0 | h0
    · simp [h0]
    · rw [h.h0 h0]
  · obtain ⟨C, -, hC⟩ := h.asymD
    exact mul_ne_zero (hω.ne k hk) (hC k hk.le).1
  · rw [mul_re_of_sym hω.sω h.sD]
    exact mul_neg_of_neg_of_pos (hω.neg y hy) (h.posD y hy.le)
  · have h1 := mul_re_of_sym hω.sω h.sB y (-y)
    simp only [neg_neg]
    push_cast at h1
    rw [neg_mul] at h1
    rw [h1]
    exact mul_neg_of_neg_of_pos (hω.neg y hy) (h.posB y hy.le)
  · obtain ⟨C, hC1, hC⟩ := h.asymD
    obtain ⟨C', hC'⟩ := hω.asym
    have hC'0 : 0 ≤ C' := (norm_nonneg _).trans (hC' 0 le_rfl)
    obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      h.dD.continuous.continuousOn
    refine ⟨C' * (max A 0 + 1 + C) + 2 * C, fun k hk => ?_⟩
    obtain ⟨-, -, h1⟩ := hC k hk
    have h2 : ‖D k‖ ≤ max A 0 + 1 + C := by
      rcases le_total ‖k‖ 1 with h3 | h3
      · linarith [hA k (by simpa using h3), le_max_left A 0]
      · have h4 : ‖D k - 1‖ ≤ C := le_trans (le_mul_of_one_le_left (norm_nonneg _) h3) h1
        have h5 : ‖D k‖ ≤ ‖D k - 1‖ + 1 := by
          calc ‖D k‖ = ‖(D k - 1) + 1‖ := by ring_nf
            _ ≤ _ := (norm_add_le _ _).trans (by simp)
        linarith [le_max_right A 0]
    calc ‖ω k * D k - 2 * I * k‖ = ‖(ω k - 2 * I * k) * D k + 2 * I * k * (D k - 1)‖ := by ring_nf
      _ ≤ ‖ω k - 2 * I * k‖ * ‖D k‖ + 2 * (‖k‖ * ‖D k - 1‖) := by
          refine (norm_add_le _ _).trans (le_of_eq ?_)
          rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_I, norm_ofNat]; ring
      _ ≤ _ := by gcongr; exact hC' k hk
  · obtain ⟨C, hC0, hC1, hC2⟩ := h.boundB
    obtain ⟨C₁, h1⟩ := hω.strip Y
    obtain ⟨C₂, h2⟩ := hdec Y
    refine ⟨|C₁| * (C * (1 + |C₂|)), fun k hk => ?_⟩
    set n := ‖k‖
    have hn : 0 ≤ n := norm_nonneg _
    have hB : ‖B k‖ ≤ C * (1 + |C₂|) * ((1 + n) ^ 6)⁻¹ := by
      rcases le_total 0 k.im with h3 | h3
      · refine (hC2 k h3).trans ?_
        calc _ ≤ C * (1 + n) ^ 6 * (|C₂| * ((1 + n) ^ 12)⁻¹) := by
              gcongr
              exact (h2 k hk).trans (by gcongr; exact le_abs_self _)
          _ = C * |C₂| * ((1 + n) ^ 6)⁻¹ := by field_simp
          _ ≤ _ := by gcongr; linarith
      · have := hC1 (-k) (by simpa using h3)
        rw [neg_neg, norm_neg] at this
        refine this.trans ?_
        gcongr
        exact le_mul_of_one_le_right hC0 (by linarith [abs_nonneg C₂])
    rw [norm_mul]
    have h4 := h1 (-k) (by simpa using hk)
    rw [norm_neg] at h4
    calc _ ≤ |C₁| * (1 + n) * (C * (1 + |C₂|) * ((1 + n) ^ 6)⁻¹) := by
          gcongr
          exact h4.trans (by gcongr; exact le_abs_self _)
      _ = |C₁| * (C * (1 + |C₂|)) * ((1 + n) ^ 5)⁻¹ := by field_simp
      _ ≤ _ := by
          gcongr
          · linarith
          · norm_num

end ResonanceSets
