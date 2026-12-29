module

public import ResonanceSets.Parity

/-!
# Signs of `w` on the imaginary axis

The analytic part of the necessity in Theorem 8.1.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open Filter Topology Complex Set

namespace ResonanceSets

variable {w b : ℂ → ℂ} {K : Finset ℝ} {S : ℂ → ℕ} {V : ℝ → ℝ} {ε : ℤ}

theorem ScatData.order_ne_top (h : ScatData w b K) (z : ℂ) : analyticOrderAt w z ≠ ⊤ := fun hz => by
  have h1 : AnalyticOnNhd ℂ w univ := h.dw.differentiableOn.analyticOnNhd isOpen_univ
  have h2 := h1.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ z)
    (analyticOrderAt_eq_top.1 hz)
  exact h.real_ne one_ne_zero (h2 (mem_univ _))

/-- A zero of `w` at the origin is simple. -/
theorem ScatData.order_zero (h : ScatData w b K) (h0 : w 0 = 0) : analyticOrderAt w 0 = 1 := by
  obtain ⟨w₁, d1, e1⟩ := exists_div_linear h.dw h0
  obtain ⟨b₁, d2, e2⟩ := exists_div_linear h.db (h.zero.trans h0)
  simp only [sub_zero] at e1 e2
  have hd : Dense ({0}ᶜ : Set ℂ) := dense_compl_singleton 0
  have hu : (fun k => b₁ k * b₁ (-k) - w₁ k * w₁ (-k)) = fun _ => 4 := by
    refine Continuous.ext_on hd (by have := d1.continuous; have := d2.continuous; fun_prop)
      continuous_const fun k hk => ?_
    have h1 := h.unit k
    rw [← e1, ← e1, ← e2, ← e2] at h1
    have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk
    exact mul_left_cancel₀ hk2 (by linear_combination h1)
  have key : ∀ f f₁ : ℂ → ℂ, Continuous f₁ → (∀ k, k * f₁ k = f k) →
      (∀ k, f (-conj k) = conj (f k)) → (f₁ 0).re = 0 := by
    intro f f₁ hf₁ he hs
    have h1 : (fun k => -f₁ (-conj k)) = fun k => conj (f₁ k) := by
      refine Continuous.ext_on hd (by fun_prop) (by fun_prop) fun k hk => ?_
      have h2 := hs k
      rw [← he, ← he, map_mul] at h2
      have hk' : conj k ≠ 0 := by simpa using hk
      exact mul_left_cancel₀ hk' (by linear_combination h2)
    have h2 := congrArg re (congrFun h1 0)
    simp at h2; linarith
  have r1 := key w w₁ d1.continuous e1 h.symw
  have r2 := key b b₁ d2.continuous e2 h.symb
  have hne : w₁ 0 ≠ 0 := fun h3 => by
    have h4 := congrArg re (congrFun hu 0)
    simp only [neg_zero, h3, mul_zero, sub_zero, mul_re, r2] at h4
    norm_num at h4
    nlinarith [mul_self_nonneg (b₁ 0).im]
  have := (h.dw.analyticAt 0).analyticOrderAt_eq_natCast (n := 1)
  rw [Nat.cast_one] at this
  exact this.2 ⟨w₁, d1.analyticAt 0, hne, Eventually.of_forall fun k => by simp [e1]⟩

/-- The number of zeros of `w` on the segment `i(-y,y)`. -/
theorem count_axis (h : ScatData w b K) (hS : InLowerHalfPlane S)
    (hord : ∀ k, k ≠ 0 → analyticOrderAt w k = addEigen S K k) (hε : ε = 1 ∨ ε = -1)
    (h0 : w 0 = 0 ↔ ε = 1) {y : ℝ} (hy : 0 < y) (h1 : w (y * I) ≠ 0)
    (h2 : w (-(y * I)) ≠ 0) :
    (ε : ℝ) * (-1) ^ axisCount S K y * ((w (-(y * I))).re * (w (y * I)).re) < 0 := by
  classical
  have hfin : {t : ℝ | t ∈ Icc (-y) y ∧ w (t * I) = 0}.Finite := by
    refine Set.Finite.of_finite_image (f := fun t : ℝ => (t : ℂ) * I)
      ((finite_zeros h.dw (K := Metric.closedBall 0 y) (fun hw => h.real_ne one_ne_zero (by
        rw [hw]; rfl)) (isCompact_closedBall 0 y)).subset ?_) fun a _ b _ h => by simpa using h
    rintro _ ⟨t, ⟨h3, h4⟩, rfl⟩
    exact ⟨by simpa using abs_le.2 h3, h4⟩
  set Z := hfin.toFinset
  have hZ : ∀ t, t ∈ Z ↔ t ∈ Icc (-y) y ∧ w (t * I) = 0 := fun t => by simp [Z]
  have e2 : ((-y : ℝ) : ℂ) * I = -(y * I) := by push_cast; ring
  have key := sign_axis h.dw h.symw h.order_ne_top Z (y₁ := -y) (y₂ := y) (by linarith)
    (fun t ht h3 => (hZ t).2 ⟨ht, h3⟩) (by rwa [e2]) h1
  rw [e2] at key
  set Z' := Z.filter fun t => t ∈ Ioo (-y) y
  have hZ' : ∀ t, t ∈ Z' ↔ t ∈ Ioo (-y) y ∧ w (t * I) = 0 := fun t => by
    rw [Finset.mem_filter, hZ]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨Ioo_subset_Icc_self h.1, h.2⟩, h.1⟩⟩
  set δ : ℕ := if w 0 = 0 then 1 else 0
  have hK0 : (0 : ℝ) ∉ K := fun h3 => lt_irrefl _ (h.pos 0 h3)
  have hS0 : S 0 = 0 := by by_contra h3; have := hS 0 h3; simp at this
  have hzero : ∀ t : ℝ, t ≠ 0 → (w (t * I) = 0 ↔ addEigen S K (t * I) ≠ 0) := fun t ht => by
    have h3 := hord (t * I) (by simpa using ht)
    rw [← not_iff_not, not_not, ← Ne, ← (h.dw.analyticAt _).analyticOrderAt_eq_zero, h3]
    norm_cast
  have hn : ∀ t ∈ Z', (analyticOrderAt w (t * I)).toNat =
      S (t * I) + (if t ∈ K then 1 else 0) + if t = 0 then δ else 0 := fun t ht => by
    rcases eq_or_ne t 0 with rfl | ht0
    · have h3 : w 0 = 0 := by simpa using ((hZ' 0).1 ht).2
      simp [hK0, hS0, δ, h3, h.order_zero h3]
    · rw [hord _ (by simpa using ht0), ENat.toNat_natCast]; simp [addEigen, ht0]
  rw [Finset.sum_congr rfl hn, Finset.sum_add_distrib, Finset.sum_add_distrib] at key
  have c1 : ∑ t ∈ Z', S (t * I) = ∑ᶠ β ∈ Ioo 0 y, S (-(β * I)) := by
    rw [finsum_mem_eq_sum_of_inter_support_eq (t := Z'.image fun t => -t),
      Finset.sum_image fun a _ b _ h => neg_injective h]
    · exact Finset.sum_congr rfl fun t _ => by congr 1; push_cast; ring
    · ext β
      simp only [mem_inter_iff, mem_Ioo, Function.mem_support, Finset.coe_image, mem_image,
        SetLike.mem_coe]
      constructor
      · rintro ⟨⟨h3, h4⟩, h5⟩
        refine ⟨⟨-β, (hZ' _).2 ⟨⟨by linarith, by linarith⟩, ?_⟩, by simp⟩, h5⟩
        rw [hzero _ (by linarith)]
        have : ((-β : ℝ) : ℂ) * I = -(β * I) := by push_cast; ring
        rw [this, addEigen]; omega
      · rintro ⟨⟨t, ht, rfl⟩, h5⟩
        have h6 := hS _ h5
        simp at h6
        exact ⟨⟨by linarith, by linarith [((hZ' t).1 ht).1.1]⟩, h5⟩
  have c2 : ∑ t ∈ Z', (if t ∈ K then 1 else 0) = (K.filter (· < y)).card := by
    rw [← Finset.card_filter]
    congr 1; ext t
    constructor
    · intro h3
      have h4 := Finset.mem_filter.1 h3
      exact Finset.mem_filter.2 ⟨h4.2, ((hZ' t).1 h4.1).1.2⟩
    · intro h3
      rw [Finset.mem_filter] at h3
      refine Finset.mem_filter.2 ?_
      rw [hZ']
      have h4 := h.pos t h3.1
      exact ⟨⟨⟨by linarith, h3.2⟩, (h.eig t h3.1).1⟩, h3.1⟩
  have c3 : ∑ t ∈ Z', (if t = 0 then δ else 0) = δ := by
    rw [Finset.sum_ite_eq']
    split_ifs with h3
    · rfl
    · have : w 0 ≠ 0 := fun h4 => h3 ((hZ' 0).2 ⟨⟨by linarith, hy⟩, by simpa using h4⟩)
      simp [δ, this]
  rw [c1, c2, c3, add_comm (finsum _), ← axisCount, pow_add] at key
  have hδ : (-1 : ℝ) ^ δ = -ε := by
    rcases hε with rfl | rfl
    · simp [δ, h0.2 rfl]
    · have : w 0 ≠ 0 := fun h3 => absurd (h0.1 h3) (by decide)
      simp [δ, this]
  rw [hδ] at key
  nlinarith

/-- The sign of the derivative at the ends of an interval of constant sign. -/
theorem deriv_sign_right {f : ℝ → ℝ} {d a b s : ℝ} (hd : HasDerivAt f d a) (h0 : f a = 0)
    (hab : a < b) (h : ∀ y ∈ Ioo a b, 0 ≤ s * f y) : 0 ≤ s * d := by
  have h1 := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left (nhdsWithin_mono a
    (show Ioi a ⊆ {a}ᶜ from fun y hy => ne_of_gt (mem_Ioi.1 hy)))
  refine ge_of_tendsto (h1.const_mul s) ?_
  filter_upwards [Ioo_mem_nhdsGT hab] with y hy
  rw [slope_def_field, h0, sub_zero, ← mul_div_assoc]
  exact div_nonneg (h y hy) (by linarith [hy.1])

theorem deriv_sign_left {f : ℝ → ℝ} {d a b s : ℝ} (hd : HasDerivAt f d b) (h0 : f b = 0)
    (hab : a < b) (h : ∀ y ∈ Ioo a b, 0 ≤ s * f y) : s * d ≤ 0 := by
  have h1 := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left (nhdsWithin_mono b
    (show Iio b ⊆ {b}ᶜ from fun y hy => ne_of_lt (mem_Iio.1 hy)))
  refine le_of_tendsto (h1.const_mul s) ?_
  filter_upwards [Ioo_mem_nhdsLT hab] with y hy
  rw [slope_def_field, h0, sub_zero, ← mul_div_assoc]
  exact div_nonpos_of_nonneg_of_nonpos (h y hy) (by linarith [hy.2])

/-- Between two neighbouring eigenvalues there is a point where `w(iy) w(-iy) < 0`. -/
theorem ScatData.exists_gap_zero (h : ScatData w b K) {κ' κ : ℝ} (hκ' : κ' ∈ K) (hκ : κ ∈ K)
    (hlt : κ' < κ) (hn : ∀ t ∈ K, ¬ (κ' < t ∧ t < κ)) :
    ∃ y, κ' < y ∧ y < κ ∧ w (y * I) ≠ 0 ∧ w (-(y * I)) ≠ 0 ∧
      (w (-(y * I))).re * (w (y * I)).re < 0 := by
  have hp' := h.pos κ' hκ'
  set W : ℝ → ℝ := fun y => (w (y * I)).re
  set β : ℝ → ℝ := fun y => (b (y * I)).re
  have hWr : ∀ y : ℝ, ((W y : ℝ) : ℂ) = w (y * I) := real_of_sym h.symw
  have hβr : ∀ y : ℝ, ((β y : ℝ) : ℂ) = b (y * I) := real_of_sym h.symb
  have hWc : Continuous W := by have := h.dw.continuous; fun_prop
  have hβc : Continuous β := by have := h.db.continuous; fun_prop
  have hWn : ∀ y ∈ Ioo κ' κ, W y ≠ 0 := fun y hy h0 => by
    have h1 : w (y * I) = 0 := by rw [← hWr, h0, ofReal_zero]
    obtain ⟨t, ht, e⟩ := h.zeros (y * I) (by simp; linarith [hy.1]) h1
    have : y = t := by simpa using e
    exact hn t ht (this ▸ hy)
  -- the derivative of `W` at an eigenvalue
  have hder : ∀ κ ∈ K, ∃ N : ℝ, 0 < N ∧ W κ = 0 ∧ β κ ≠ 0 ∧ HasDerivAt W (-(N * β κ)) κ := by
    intro κ hκ
    obtain ⟨h1, N, hN, h2⟩ := h.eig κ hκ
    have hβ0 : β κ ≠ 0 := fun h3 => by
      have h4 := (h.eig' hκ).2
      rw [← hβr, h3, ofReal_zero, mul_zero] at h2
      exact h4 ((mul_eq_zero.1 h2).resolve_left (by exact_mod_cast hN.ne'))
    refine ⟨N⁻¹, by positivity, by simp only [W]; rw [h1]; simp, hβ0, ?_⟩
    have h3 : HasDerivAt (fun y : ℝ => (y : ℂ) * I) (1 * I) κ := ofRealCLM.hasDerivAt.mul_const I
    have h4 := (h.dw (κ * I)).hasDerivAt.comp κ h3
    have h5 := reCLM.hasFDerivAt.comp_hasDerivAt κ h4
    refine h5.congr_deriv ?_
    have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have h6 : deriv w (κ * I) * (1 * I) = ((-(N⁻¹ * β κ) : ℝ) : ℂ) := by
      push_cast; rw [hβr]
      field_simp
      linear_combination I * h2 + b (κ * I) * I_sq
    rw [h6]; simp
  obtain ⟨N', hN', z', n', d'⟩ := hder κ' hκ'
  obtain ⟨N, hN, z, n, d⟩ := hder κ hκ
  -- constant sign of `W` between the eigenvalues
  obtain ⟨s, hs, hsW⟩ : ∃ s : ℝ, s ≠ 0 ∧ ∀ y ∈ Ioo κ' κ, 0 ≤ s * W y := by
    set m := (κ' + κ) / 2
    have hm : m ∈ Ioo κ' κ := ⟨by simp only [m]; linarith, by simp only [m]; linarith⟩
    refine ⟨W m, hWn m hm, fun y hy => ?_⟩
    by_contra h1
    have h2 : (0 : ℝ) ∈ uIcc (W m) (W y) := by
      rw [mem_uIcc]
      rcases le_total 0 (W m) with h3 | h3
      · right; exact ⟨by by_contra h4; exact h1 (mul_nonneg h3 (not_le.1 h4).le), h3⟩
      · left; exact ⟨h3, by by_contra h4; exact h1 (mul_nonneg_of_nonpos_of_nonpos h3 (not_le.1 h4).le)⟩
    obtain ⟨u, hu, hu0⟩ := intermediate_value_uIcc hWc.continuousOn h2
    exact hWn u (ordConnected_Ioo.uIcc_subset hm hy hu) hu0
  have h1 := deriv_sign_right d' z' hlt hsW
  have h2 := deriv_sign_left d z hlt hsW
  have hββ : β κ' * β κ < 0 := by
    have h3 : (s * -(N' * β κ')) * (s * -(N * β κ)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1 h2
    have h4 : (s ^ 2 * N' * N) * (β κ' * β κ) ≤ 0 := by nlinarith
    have h5 : 0 < s ^ 2 * N' * N := by positivity
    have h6 : β κ' * β κ ≤ 0 := by
      by_contra h7; exact absurd h4 (not_le.2 (mul_pos h5 (not_le.1 h7)))
    exact lt_of_le_of_ne h6 (mul_ne_zero n' n)
  have h3 : (0 : ℝ) ∈ uIcc (β κ') (β κ) := by
    rw [mem_uIcc]
    rcases le_total 0 (β κ') with h4 | h4
    · right; exact ⟨by by_contra h5; exact absurd hββ (not_lt.2 (mul_nonneg h4 (not_le.1 h5).le)), h4⟩
    · left; exact ⟨h4, by
        by_contra h5
        exact absurd hββ (not_lt.2 (mul_nonneg_of_nonpos_of_nonpos h4 (not_le.1 h5).le))⟩
  obtain ⟨y, hy, hy0⟩ := intermediate_value_uIcc hβc.continuousOn h3
  rw [uIcc_of_le hlt.le] at hy
  have hy1 : κ' < y := lt_of_le_of_ne hy.1 (by rintro rfl; exact n' hy0)
  have hy2 : y < κ := lt_of_le_of_ne hy.2 (by rintro rfl; exact n hy0)
  have hy3 : 0 < y := hp'.trans hy1
  have h4 := h.unit (y * I)
  rw [← hβr, hy0, ofReal_zero, zero_mul, sub_zero] at h4
  have h5 : w (y * I) * w (-(y * I)) = ((-(4 * y ^ 2) : ℝ) : ℂ) := by
    rw [h4]; push_cast; linear_combination 4 * y ^ 2 * I_sq
  have h6 : (-(4 * y ^ 2) : ℝ) ≠ 0 := by nlinarith
  have h7 : w (y * I) * w (-(y * I)) ≠ 0 := by rw [h5]; exact_mod_cast h6
  refine ⟨y, hy1, hy2, left_ne_zero_of_mul h7, right_ne_zero_of_mul h7, ?_⟩
  have e2 : ((-y : ℝ) : ℂ) * I = -(y * I) := by push_cast; ring
  have h8 := congrArg re h5
  rw [← hWr, ← e2, ← hWr, ← ofReal_mul, ofReal_re, ofReal_re] at h8
  rw [← e2]
  change W (-y) * W y < 0
  nlinarith

end ResonanceSets
