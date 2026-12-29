module

public import ResonanceSets.Blaschke
public import ResonanceSets.RightSolution

/-!
# Adding eigenvalues

Let `w₀, b₀` be data without zeros in the upper half-plane, `w₀(-iκ) = 0` for `κ ∈ K`, and let
`b₀(iy) > 0` for some `y` in each gap of `K`. Moving the zeros `-iκ` of `w₀` to `iκ` and one zero of
`b₀` in each gap to the lower half-plane gives scattering data with the eigenvalues `-κ²`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open Filter Topology Complex Set

namespace ResonanceSets

variable {w₀ b₀ : ℂ → ℂ} {K : Finset ℝ}

/-- The sign of the products over `K` and over the gaps. -/
theorem prod_sign_pos {β : ℝ → ℝ} (T : Finset ℝ)
    (hT : ∀ t, t ∈ T ↔ t ∈ K ∧ ∃ κ ∈ K, t < κ) (hβ : ∀ t ∈ T, t < β t ∧ ∀ κ ∈ K, t < κ → β t < κ)
    {κ : ℝ} (hκ : κ ∈ K) : 0 < (∏ t ∈ K.erase κ, (κ - t)) * ∏ t ∈ T, (κ - β t) := by
  classical
  set M := K.max' ⟨κ, hκ⟩
  have hM : M ∈ K := K.max'_mem _
  have hMle : ∀ t ∈ K, t ≤ M := fun t ht => K.le_max' t ht
  have hTM : T = K.erase M := by
    ext t
    rw [hT, Finset.mem_erase]
    constructor
    · rintro ⟨h1, s, hs, h2⟩
      exact ⟨(h2.trans_le (hMle s hs)).ne, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, M, hM, lt_of_le_of_ne (hMle t h2) h1⟩
  have hpos : ∀ t ∈ T, t ≠ κ → 0 < (κ - t) * (κ - β t) := fun t ht hne => by
    obtain ⟨h1, h2⟩ := hβ t ht
    rcases lt_or_gt_of_ne hne with h | h
    · exact mul_pos (by linarith) (by linarith [h2 κ hκ h])
    · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  rcases eq_or_ne κ M with h | h
  · rw [h, ← hTM, ← Finset.prod_mul_distrib, ← h]
    refine Finset.prod_pos fun t ht => hpos t ht ?_
    rw [hTM, ← h] at ht; exact Finset.ne_of_mem_erase ht
  · have hκT : κ ∈ T := by rw [hTM]; exact Finset.mem_erase.2 ⟨h, hκ⟩
    have hMe : M ∈ K.erase κ := Finset.mem_erase.2 ⟨h.symm, hM⟩
    rw [← Finset.mul_prod_erase _ _ hMe, ← Finset.mul_prod_erase T _ hκT]
    have e : (K.erase κ).erase M = T.erase κ := by rw [hTM, Finset.erase_right_comm]
    rw [e]
    have h1 : 0 < (∏ t ∈ T.erase κ, (κ - t)) * ∏ t ∈ T.erase κ, (κ - β t) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_pos fun t ht =>
        hpos t (Finset.mem_of_mem_erase ht) (Finset.ne_of_mem_erase ht)
    have h2 : κ - M < 0 := sub_neg.2 (lt_of_le_of_ne (hMle κ hκ) h)
    have h3 : κ - β κ < 0 := by linarith [(hβ κ hκT).1]
    calc 0 < (κ - M) * (κ - β κ) *
          ((∏ t ∈ T.erase κ, (κ - t)) * ∏ t ∈ T.erase κ, (κ - β t)) :=
          mul_pos (mul_pos_of_neg_of_neg h2 h3) h1
      _ = _ := by ring

/-- The condition at the eigenvalues. -/
theorem eig_aux {w b : ℂ → ℂ} (hP : Pre w₀ b₀) (hpos : ∀ κ ∈ K, 0 < κ) (dw : Differentiable ℂ w)
    {β : ℝ → ℝ} (T : Finset ℝ) (hT : ∀ t, t ∈ T ↔ t ∈ K ∧ ∃ κ ∈ K, t < κ)
    (hβ : ∀ t ∈ T, t < β t ∧ ∀ κ ∈ K, t < κ → β t < κ)
    (hw : ∀ k, w k * ∏ κ ∈ K, (k + κ * I) = w₀ k * ∏ κ ∈ K, (k - κ * I))
    (hb : ∀ k, b k * ∏ t ∈ T, (k - β t * I) = -b₀ k * ∏ t ∈ T, (k + β t * I)) {κ : ℝ}
    (hκ : κ ∈ K) (hz : w₀ (-(κ * I)) = 0) :
    w (κ * I) = 0 ∧ ∃ N : ℝ, 0 < N ∧ N * deriv w (κ * I) = I * b (κ * I) := by
  classical
  have hκ0 := hpos κ hκ
  have hβ0 : ∀ t ∈ T, 0 < β t := fun t ht => (hpos t ((hT t).1 ht).1).trans (hβ t ht).1
  have pI : ∀ (S : Finset ℝ) (c : ℝ → ℝ), (∏ t ∈ S, ((c t : ℂ) * I)) =
      I ^ S.card * ((∏ t ∈ S, c t : ℝ) : ℂ) := fun S c => by
    rw [Finset.prod_mul_distrib, Finset.prod_const, ofReal_prod, mul_comm]
  -- the products at the point `iκ`
  set P₁ := ∏ t ∈ K, (κ + t)
  set P₂ := ∏ t ∈ K.erase κ, (κ - t)
  set P₃ := ∏ t ∈ T, (κ - β t)
  set P₄ := ∏ t ∈ T, (κ + β t)
  have hP₁ : 0 < P₁ := Finset.prod_pos fun t ht => by linarith [hpos t ht]
  have hP₄ : 0 < P₄ := Finset.prod_pos fun t ht => by linarith [hβ0 t ht]
  have hP₂₃ : 0 < P₂ * P₃ := prod_sign_pos T hT hβ hκ
  have hP₃0 : P₃ ≠ 0 := right_ne_zero_of_mul hP₂₃.ne'
  have hP₂0 : P₂ ≠ 0 := left_ne_zero_of_mul hP₂₃.ne'
  have e₁ : ∏ t ∈ K, ((κ : ℂ) * I + t * I) = I ^ K.card * P₁ := by
    rw [← pI]; exact Finset.prod_congr rfl fun t _ => by push_cast; ring
  have e₂ : ∏ t ∈ K.erase κ, ((κ : ℂ) * I - t * I) = I ^ (K.card - 1) * P₂ := by
    rw [← Finset.card_erase_of_mem hκ, ← pI]
    exact Finset.prod_congr rfl fun t _ => by push_cast; ring
  have e₃ : ∏ t ∈ T, ((κ : ℂ) * I - β t * I) = I ^ T.card * P₃ := by
    rw [← pI]; exact Finset.prod_congr rfl fun t _ => by push_cast; ring
  have e₄ : ∏ t ∈ T, ((κ : ℂ) * I + β t * I) = I ^ T.card * P₄ := by
    rw [← pI]; exact Finset.prod_congr rfl fun t _ => by push_cast; ring
  have hIn : ∀ n : ℕ, (I : ℂ) ^ n ≠ 0 := fun n => pow_ne_zero _ I_ne_zero
  have hc1 : (P₁ : ℂ) ≠ 0 := by exact_mod_cast hP₁.ne'
  have hc3 : (P₃ : ℂ) ≠ 0 := by exact_mod_cast hP₃0
  have hw0 : w (κ * I) = 0 := by
    have h1 := hw (κ * I)
    rw [e₁, Finset.prod_eq_zero (f := fun t : ℝ => (κ : ℂ) * I - t * I) hκ (sub_self _),
      mul_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_right (mul_ne_zero (hIn _) hc1)
  -- the derivative
  have hder : deriv w (κ * I) * (I ^ K.card * P₁) = w₀ (κ * I) * (I ^ (K.card - 1) * P₂) := by
    have d1 : HasDerivAt (fun k => w k * ∏ t ∈ K, (k + t * I)) _ (κ * I : ℂ) :=
      (dw _).hasDerivAt.mul (DifferentiableAt.hasDerivAt (by fun_prop))
    have d2 : HasDerivAt (fun k : ℂ => (k - κ * I) * (w₀ k * ∏ t ∈ K.erase κ, (k - t * I))) _
        (κ * I : ℂ) := ((hasDerivAt_id _).sub_const _).mul
      (DifferentiableAt.hasDerivAt (by have := hP.dw; fun_prop))
    have e : (fun k => w k * ∏ t ∈ K, (k + t * I)) =
        fun k => (k - κ * I) * (w₀ k * ∏ t ∈ K.erase κ, (k - t * I)) := funext fun k => by
      rw [hw, ← Finset.mul_prod_erase K _ hκ]; ring
    rw [e] at d1
    have h1 := d1.unique d2
    rw [hw0, zero_mul, add_zero, e₁, e₂] at h1
    rw [h1]; simp
  have hbκ : b (κ * I) * P₃ = -b₀ (κ * I) * P₄ := by
    have h1 := hb (κ * I)
    rw [e₃, e₄] at h1
    exact mul_left_cancel₀ (hIn T.card) (by linear_combination h1)
  -- signs
  have hα := hP.negw κ hκ0
  have hr := real_of_sym hP.symw κ
  have hrb := real_of_sym hP.symb κ
  set α := (w₀ (κ * I)).re
  set α' := (b₀ (κ * I)).re
  have hα' : α' < 0 := by
    have h1 := hP.unit (κ * I)
    rw [hz, mul_zero, zero_sub] at h1
    have h2 := hP.negb κ hκ0
    have h3 := real_of_sym hP.symb (-κ)
    push_cast at h3; rw [neg_mul] at h3
    rw [← h3, ← hrb] at h1
    have h4 : α' * (b₀ (-(κ * I))).re = 4 * κ ^ 2 := by
      have h5 : ((α' * (b₀ (-(κ * I))).re : ℝ) : ℂ) = ((4 * κ ^ 2 : ℝ) : ℂ) := by
        push_cast; linear_combination -h1 - 4 * κ ^ 2 * I_sq
      exact_mod_cast h5
    by_contra h5
    have : 0 < 4 * κ ^ 2 := by positivity
    nlinarith [mul_nonneg (not_lt.1 h5) (neg_nonneg.2 h2.le)]
  refine ⟨hw0, α' * P₄ * P₁ / (P₂ * P₃ * α), ?_, ?_⟩
  · exact div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hα' hP₄) hP₁)
      (mul_neg_of_pos_of_neg hP₂₃ hα)
  · have hc2 : (P₂ : ℂ) ≠ 0 := by exact_mod_cast hP₂0
    have hcα : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne
    have hK1 : K.card = K.card - 1 + 1 := by
      have := Finset.card_pos.2 ⟨κ, hκ⟩; omega
    have h1 : deriv w (κ * I) * (I * P₁) = α * P₂ := by
      rw [hK1, pow_succ, Nat.add_sub_cancel, ← hr] at hder
      exact mul_left_cancel₀ (hIn (K.card - 1)) (by linear_combination hder)
    rw [← hrb] at hbκ
    push_cast
    rw [div_mul_eq_mul_div, div_eq_iff (by simp [hc2, hc3, hcα])]
    linear_combination -(I * α' * P₄) * h1 - I * P₂ * α * hbκ +
      α' * P₄ * P₁ * deriv w (κ * I) * I_sq

/-- A zero of `b₀` between two neighbouring points. -/
theorem Pre.exists_zero_gap (hP : Pre w₀ b₀) {t : ℝ} (ht : 0 < t) (hz : w₀ (-(t * I)) = 0)
    (hgap : ∃ y, t < y ∧ (∀ κ ∈ K, t < κ → y < κ) ∧ 0 < (b₀ (y * I)).re) :
    ∃ β : ℝ, (t < β ∧ ∀ κ ∈ K, t < κ → β < κ) ∧ b₀ (β * I) = 0 := by
    obtain ⟨y, h1, h2, h3⟩ := hgap
    have h4 : (b₀ (t * I)).re < 0 := by
      have e1 := hP.unit (t * I)
      rw [hz, mul_zero, zero_sub] at e1
      have e2 := hP.negb t (ht)
      have e3 := real_of_sym hP.symb (-t)
      push_cast at e3; rw [neg_mul] at e3
      rw [← e3, ← real_of_sym hP.symb t] at e1
      have h4 : (b₀ (t * I)).re * (b₀ (-(t * I))).re = 4 * t ^ 2 := by
        have h5 : (((b₀ (t * I)).re * (b₀ (-(t * I))).re : ℝ) : ℂ) = ((4 * t ^ 2 : ℝ) : ℂ) := by
          push_cast; linear_combination -e1 - 4 * t ^ 2 * I_sq
        exact_mod_cast h5
      by_contra h5
      have : 0 < 4 * t ^ 2 := by positivity
      nlinarith [mul_nonneg (not_lt.1 h5) (neg_nonneg.2 e2.le)]
    have hc : ContinuousOn (fun s : ℝ => (b₀ (s * I)).re) (Icc t y) := by
      have := hP.db.continuous
      exact Continuous.continuousOn (by fun_prop)
    obtain ⟨β, hβ, h5⟩ := intermediate_value_Ioo h1.le hc ⟨h4, h3⟩
    refine ⟨β, ⟨hβ.1, fun κ hκ hκt => hβ.2.trans (h2 κ hκ hκt)⟩, ?_⟩
    rw [← real_of_sym hP.symb β]
    simp only at h5; rw [h5, ofReal_zero]

theorem card_sign (T : Finset ℝ) (hT : ∀ t, t ∈ T ↔ t ∈ K ∧ ∃ κ ∈ K, t < κ) :
    (if K = ∅ then 1 else -1 : ℂ) * (-1) ^ T.card = (-1) ^ K.card := by
  rcases K.eq_empty_or_nonempty with h | h
  · have : T = ∅ := by ext t; simp [hT, h]
    simp [h, this]
  · have h1 : T = K.erase (K.max' h) := by
      ext t
      rw [hT, Finset.mem_erase]
      constructor
      · rintro ⟨h1, r, hr, h2⟩
        exact ⟨(h2.trans_le (K.le_max' r hr)).ne, h1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h2, _, K.max'_mem h, lt_of_le_of_ne (K.le_max' t h2) h1⟩
    have h2 : T.card = K.card - 1 := by rw [h1, Finset.card_erase_of_mem (K.max'_mem h)]
    have h3 := Finset.card_pos.2 h
    obtain ⟨n, hn⟩ : ∃ n, K.card = n + 1 := ⟨K.card - 1, by omega⟩
    rw [h2, hn, Nat.add_sub_cancel]
    simp [h.ne_empty, pow_succ]

/-- The condition `w(0) = b(0)` after moving the zeros. -/
theorem zero_moved {w₀ b₀ w b₁ s : ℂ} (h0 : b₀ = w₀) (T : Finset ℝ) {β : ℝ → ℝ}
    (hKc : s * (-1) ^ T.card = (-1) ^ K.card) (hK : ∀ κ ∈ K, κ ≠ 0) (hβ : ∀ t ∈ T, β t ≠ 0)
    (h1 : w * ∏ κ ∈ K, (0 + κ * I) = w₀ * ∏ κ ∈ K, (0 - κ * I))
    (h2 : b₁ * ∏ t ∈ T, (0 - β t * I) = b₀ * ∏ t ∈ T, (0 + β t * I)) : s * b₁ = w := by
  have p : ∀ (S : Finset ℝ) (a : ℝ → ℂ), (∀ t ∈ S, a t ≠ 0) → ∏ t ∈ S, (0 - a t) =
      (-1) ^ S.card * ∏ t ∈ S, (0 + a t) ∧ ∏ t ∈ S, (0 + a t) ≠ 0 := fun S a ha => by
    constructor
    · have := prod_neg_flip S a 0; rwa [neg_zero] at this
    · exact Finset.prod_ne_zero_iff.2 fun t ht => by rw [zero_add]; exact ha t ht
  obtain ⟨p1, p2⟩ := p K (fun κ => κ * I) fun κ hκ => by simpa using hK κ hκ
  obtain ⟨p3, p4⟩ := p T (fun t => β t * I) fun t ht => by
    simpa using hβ t ht
  rw [p1] at h1; rw [p3] at h2
  have h3 : w = (-1) ^ K.card * w₀ := mul_right_cancel₀ p2 (by linear_combination h1)
  have h4 : b₁ * (-1) ^ T.card = b₀ := mul_right_cancel₀ p4 (by linear_combination h2)
  have h5 : ((-1 : ℂ) ^ T.card) * (-1) ^ T.card = 1 := by rw [← mul_pow]; simp
  rw [h3, ← hKc, ← h0, ← h4]
  linear_combination -s * b₁ * h5

theorem asym_moved {w₀ w : ℂ → ℂ} {C₃ R : ℝ}
    (h0 : ∃ C : ℝ, ∀ k : ℂ, 0 ≤ k.im → ‖w₀ k - 2 * I * k‖ ≤ C) (hw : Continuous w)
    (hbig : ∀ k : ℂ, 2 * R ≤ ‖k‖ → ∃ q, w k = w₀ k * q ∧ ‖q‖ ≤ C₃ ∧ ‖k‖ * ‖q - 1‖ ≤ C₃) :
    ∃ C : ℝ, ∀ k : ℂ, 0 ≤ k.im → ‖w k - 2 * I * k‖ ≤ C := by
  obtain ⟨C, hC⟩ := h0
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 le_rfl)
  obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : ℂ) (2 * R)).exists_bound_of_continuousOn
    (f := fun k => w k - 2 * I * k) (by fun_prop)
  refine ⟨max A (C * C₃ + 2 * C₃), fun k hk => ?_⟩
  rcases le_total ‖k‖ (2 * R) with h | h
  · exact (hA k (by simpa using h)).trans (le_max_left _ _)
  · obtain ⟨q, h1, h2, h3⟩ := hbig k h
    refine le_trans ?_ (le_max_right _ _)
    calc ‖w k - 2 * I * k‖ = ‖(w₀ k - 2 * I * k) * q + 2 * I * k * (q - 1)‖ := by
          rw [h1]; ring_nf
      _ ≤ ‖w₀ k - 2 * I * k‖ * ‖q‖ + 2 * (‖k‖ * ‖q - 1‖) := by
          refine (norm_add_le _ _).trans (le_of_eq ?_)
          rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_I, norm_ofNat]; ring
      _ ≤ _ := by gcongr; exact hC k hk

theorem decay_moved {b₀ b : ℂ → ℂ} {C₁ R Y : ℝ} (hR : 0 < R) (hC₁ : 0 ≤ C₁)
    (h0 : ∃ C : ℝ, ∀ k : ℂ, |k.im| ≤ Y → ‖b₀ k‖ ≤ C * ((1 + ‖k‖) ^ 4)⁻¹) (hb : Continuous b)
    (hbig : ∀ k : ℂ, 2 * R ≤ ‖k‖ → ‖b k‖ ≤ C₁ * ‖b₀ k‖) :
    ∃ C : ℝ, ∀ k : ℂ, |k.im| ≤ Y → ‖b k‖ ≤ C * ((1 + ‖k‖) ^ 4)⁻¹ := by
  obtain ⟨C, hC⟩ := h0
  obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : ℂ) (2 * R)).exists_bound_of_continuousOn
    (f := fun k => b k) hb.continuousOn
  refine ⟨max (A * (1 + 2 * R) ^ 4) (C₁ * C), fun k hk => ?_⟩
  rcases le_total ‖k‖ (2 * R) with h | h
  · have h1 := hA k (by simpa using h)
    have hA0 := (norm_nonneg _).trans h1
    calc ‖b k‖ ≤ A * (1 + 2 * R) ^ 4 * ((1 + 2 * R) ^ 4)⁻¹ := by
          rw [mul_inv_cancel_right₀ (by positivity)]; exact h1
      _ ≤ A * (1 + 2 * R) ^ 4 * ((1 + ‖k‖) ^ 4)⁻¹ := by gcongr
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · calc ‖b k‖ ≤ C₁ * (C * ((1 + ‖k‖) ^ 4)⁻¹) :=
          (hbig k h).trans (by gcongr; exact hC k hk)
      _ = C₁ * C * ((1 + ‖k‖) ^ 4)⁻¹ := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-- Adding eigenvalues to the data. -/
theorem Pre.addEigen (hP : Pre w₀ b₀) (hpos : ∀ κ ∈ K, 0 < κ) (hz : ∀ κ ∈ K, w₀ (-(κ * I)) = 0)
    (hgap : ∀ t ∈ K, (∃ κ ∈ K, t < κ) → ∃ y, t < y ∧ (∀ κ ∈ K, t < κ → y < κ) ∧
      0 < (b₀ (y * I)).re) :
    ∃ w b : ℂ → ℂ, ScatData w b K ∧ StripDecay b ∧
      (∀ k, w k * ∏ κ ∈ K, (k + κ * I) = w₀ k * ∏ κ ∈ K, (k - κ * I)) ∧
      ∃ C R : ℝ, 0 < C ∧ ∀ k : ℂ, R ≤ ‖k‖ → ‖b k‖ ≤ C * ‖b₀ k‖ ∧ ‖w₀ k‖ ≤ C * ‖w k‖ := by
  classical
  set T := K.filter fun t => ∃ κ ∈ K, t < κ
  have hT : ∀ t, t ∈ T ↔ t ∈ K ∧ ∃ κ ∈ K, t < κ := fun t => by simp [T]
  -- a zero of `b₀` in each gap
  have hzero : ∀ t, ∃ β : ℝ, t ∈ T → (t < β ∧ ∀ κ ∈ K, t < κ → β < κ) ∧ b₀ (β * I) = 0 := by
    intro t
    by_cases ht : t ∈ T
    · obtain ⟨htK, hκ⟩ := (hT t).1 ht
      obtain ⟨β, h1, h2⟩ := hP.exists_zero_gap (hpos t htK) (hz t htK) (hgap t htK hκ)
      exact ⟨β, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose β hβ using hzero
  have hβ1 : ∀ t ∈ T, t < β t ∧ ∀ κ ∈ K, t < κ → β t < κ := fun t ht => (hβ t ht).1
  have hinj : Set.InjOn (fun t => (β t : ℂ) * I) T := by
    intro s hs t ht h
    have h1 : β s = β t := by simpa using h
    by_contra hne
    rcases lt_or_gt_of_ne hne with h2 | h2
    · linarith [(hβ1 s hs).2 t ((hT t).1 ht).1 h2, (hβ1 t ht).1]
    · linarith [(hβ1 t ht).2 s ((hT s).1 hs).1 h2, (hβ1 s hs).1]
  obtain ⟨w, dw, hw'⟩ := exists_move hP.dw K (fun κ : ℝ => -(κ * I : ℂ))
    (fun s _ t _ h => by simpa using h) hz
  obtain ⟨b₁, db₁, hb₁⟩ := exists_move hP.db T (fun t => (β t : ℂ) * I) hinj
    fun t ht => (hβ t ht).2
  have hw : ∀ k, w k * ∏ κ ∈ K, (k + κ * I) = w₀ k * ∏ κ ∈ K, (k - κ * I) := fun k => by
    simpa [sub_eq_add_neg] using hw' k
  set s : ℂ := if K = ∅ then 1 else -1
  have hs : s * s = 1 := by simp only [s]; split_ifs <;> ring
  have hs' : conj s = s := by simp only [s]; split_ifs <;> simp
  have hsn : ‖s‖ = 1 := by simp only [s]; split_ifs <;> simp
  have hKc : s * (-1) ^ T.card = (-1) ^ K.card := card_sign T hT
  -- estimates
  set R := topY K
  have hR : 0 < R := by linarith [one_le_topY K]
  have hβR : ∀ t ∈ T, ‖(β t : ℂ) * I‖ ≤ R := fun t ht => by
    obtain ⟨htK, κ, hκ, h1⟩ := (hT t).1 ht
    obtain ⟨h2, h3⟩ := hβ1 t ht
    rw [norm_mul, norm_I, mul_one, norm_real,
      Real.norm_of_nonneg ((hpos t htK).le.trans h2.le)]
    exact (h3 κ hκ h1).le.trans (lt_topY hκ).le
  have hKR : ∀ κ ∈ K, ‖(κ : ℂ) * I‖ ≤ R := fun κ hκ => by
    rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg (hpos κ hκ).le]
    exact (lt_topY hκ).le
  obtain ⟨C₁, hC₁, r1⟩ := move_ratio T (fun t => (β t : ℂ) * I) hR hβR
  obtain ⟨C₂, hC₂, r2⟩ := move_ratio K (fun κ : ℝ => (κ : ℂ) * I) hR hKR
  obtain ⟨C₃, hC₃, r3⟩ := move_ratio K (fun κ : ℝ => -((κ : ℂ) * I)) hR
    fun κ hκ => by rw [norm_neg]; exact hKR κ hκ
  have hne : ∀ (S : Finset ℝ) (a : ℝ → ℂ), (∀ t ∈ S, ‖a t‖ ≤ R) → ∀ k : ℂ, 2 * R ≤ ‖k‖ →
      ∏ t ∈ S, (k - a t) ≠ 0 := fun S a ha k hk => Finset.prod_ne_zero_iff.2 fun t ht h => by
    have := ha t ht; rw [← sub_eq_zero.1 h] at this; linarith
  have hbig : ∀ k : ℂ, 2 * R ≤ ‖k‖ → ‖s * b₁ k‖ ≤ C₁ * ‖b₀ k‖ ∧ ‖w₀ k‖ ≤ C₂ * ‖w k‖ ∧
      ∃ q, w k = w₀ k * q ∧ ‖q‖ ≤ C₃ ∧ ‖k‖ * ‖q - 1‖ ≤ C₃ := by
    intro k hk
    obtain ⟨q, h1, -, h3⟩ := r1 k hk
    obtain ⟨q', h1', -, h3'⟩ := r2 k hk
    obtain ⟨q'', h1'', h2'', h3''⟩ := r3 k hk
    have n1 := hne T _ hβR k hk
    have n2 := hne K _ hKR k hk
    have n3 := hne K _ (fun κ hκ => by rw [norm_neg]; exact hKR κ hκ) k hk
    simp only [sub_neg_eq_add, ← sub_eq_add_neg] at h3'' n3
    have e1 : b₁ k = b₀ k * q := mul_right_cancel₀ n1 (by rw [hb₁, h3]; ring)
    have e2 : w₀ k = w k * q' := mul_right_cancel₀ n2 (by rw [← hw, h3']; ring)
    have e3 : w k = w₀ k * q'' := mul_right_cancel₀ n3 (by rw [hw, h3'']; ring)
    refine ⟨?_, ?_, q'', e3, h1'', h2''⟩
    · rw [norm_mul, hsn, one_mul, e1, norm_mul, mul_comm]; gcongr
    · conv_lhs => rw [e2, norm_mul, mul_comm]
      gcongr
  refine ⟨w, fun k => s * b₁ k, ⟨dw, db₁.const_mul _, fun k => ?_, ?_, fun k => ?_, ?_, hpos,
    fun k hk h0 => ?_, fun κ hκ => ?_, ?_⟩, fun Y => ?_, hw, max C₁ C₂, 2 * R, by positivity,
    fun k hk => ⟨(hbig k hk).1.trans (by gcongr; exact le_max_left _ _),
      (hbig k hk).2.1.trans (by gcongr; exact le_max_right _ _)⟩⟩
  · have h1 := move_prod hP.dw.continuous dw.continuous hw' k
    have h2 := move_prod hP.db.continuous db₁.continuous hb₁ k
    rw [← hP.unit k, h1]
    linear_combination -b₁ k * b₁ (-k) * hs - h2
  · exact move_sym hP.symw dw.continuous (fun t _ => by simp) hw'
  · have := move_sym hP.symb db₁.continuous (fun t _ => by simp) hb₁ k
    simp only [map_mul, hs', this]
  · exact zero_moved hP.zero T hKc (fun κ hκ => (hpos κ hκ).ne') (fun t ht =>
      ((hpos t ((hT t).1 ht).1).trans (hβ1 t ht).1).ne') (hw 0) (hb₁ 0)
  · have h1 := hw k
    rw [h0, zero_mul] at h1
    have h2 := (mul_eq_zero.1 h1.symm).resolve_left (hP.ne k hk)
    obtain ⟨κ, hκ, h3⟩ := Finset.prod_eq_zero_iff.1 h2
    exact ⟨κ, hκ, sub_eq_zero.1 h3⟩
  · refine eig_aux (b := fun k => s * b₁ k) hP hpos dw T hT hβ1 hw (fun k => ?_) hκ (hz κ hκ)
    have : s = -1 := by simp [s, Finset.ne_empty_of_mem hκ]
    simp only [this]
    linear_combination -hb₁ k
  · exact asym_moved hP.asym dw.continuous fun k hk => (hbig k hk).2.2
  · exact decay_moved hR (by linarith) (hP.decay Y) (db₁.const_mul s).continuous fun k hk => (hbig k hk).1

end ResonanceSets
