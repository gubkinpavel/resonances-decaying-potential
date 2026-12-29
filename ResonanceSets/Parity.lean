module

public import ResonanceSets.Construct
public import ResonanceSets.Main
public import ResonanceSets.QFun
public import ResonanceSets.OfPotential
public import ResonanceSets.Divide

/-!
# Necessity of the parity condition

Theorem 8.1 (necessity) and Corollary 8.2.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open Filter Topology Complex Set

namespace ResonanceSets

/-- The sign of a real polynomial-like product: `(y - t)^n` for `t` in a finite set. -/
theorem sign_prod (Z : Finset ℝ) (n : ℝ → ℕ) {y : ℝ} (hy : ∀ t ∈ Z, n t ≠ 0 → y ≠ t) :
    0 < (-1) ^ (∑ t ∈ Z with y < t, n t) * ∏ t ∈ Z, (y - t) ^ n t := by
  rw [Finset.sum_filter, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_pos fun t ht => ?_
  by_cases hn : n t = 0
  · simp [hn]
  have h0 := hy t ht hn
  split_ifs with h
  · rw [← mul_pow]; exact pow_pos (by linarith) _
  · rw [pow_zero, one_mul]
    exact pow_pos (sub_pos.2 (lt_of_le_of_ne (not_lt.1 h) h0.symm)) _

/-- The sign of an entire function, real on the imaginary axis, in terms of its zeros. -/
theorem sign_axis {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hs : ∀ k, f (-conj k) = conj (f k))
    (hord : ∀ z, analyticOrderAt f z ≠ ⊤) (Z : Finset ℝ) {y₁ y₂ : ℝ} (h12 : y₁ ≤ y₂)
    (hZ : ∀ t : ℝ, t ∈ Icc y₁ y₂ → f (t * I) = 0 → t ∈ Z)
    (h1 : f (y₁ * I) ≠ 0) (h2 : f (y₂ * I) ≠ 0) :
    0 < (-1) ^ (∑ t ∈ Z with t ∈ Ioo y₁ y₂, (analyticOrderAt f (t * I)).toNat) *
      ((f (y₁ * I)).re * (f (y₂ * I)).re) := by
  classical
  set n : ℝ → ℕ := fun t => (analyticOrderAt f (t * I)).toNat
  set e : ℝ ↪ ℂ := ⟨fun t => (t : ℂ) * I, fun a b h => by simpa using h⟩
  obtain ⟨g, dg, hg0, hg⟩ := exists_divide hf (Z.map e) hord
  -- values on the axis
  set N := ∑ t ∈ Z, n t
  have hval : ∀ y : ℝ, f (y * I) = I ^ N * (((∏ t ∈ Z, (y - t) ^ n t : ℝ)) : ℂ) * g (y * I) := by
    intro y
    rw [hg, Finset.prod_map]
    congr 1
    rw [ofReal_prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ => ?_
    change ((y : ℂ) * I - (t : ℂ) * I) ^ n t = _
    push_cast
    rw [← mul_pow]; congr 1; ring
  set G : ℝ → ℝ := fun y => (I ^ N * g (y * I)).re
  have hGc : Continuous G := by have := dg.continuous; fun_prop
  have hGr : ∀ y : ℝ, ((G y : ℝ) : ℂ) = I ^ N * g (y * I) := by
    -- first away from the zeros, then by continuity
    have hd : Dense ((Z : Set ℝ)ᶜ) := Z.finite_toSet.countable.dense_compl ℝ
    have : (fun y : ℝ => ((G y : ℝ) : ℂ)) = fun y : ℝ => I ^ N * g (y * I) := by
      refine Continuous.ext_on hd (by fun_prop) (by have := dg.continuous; fun_prop) fun y hy => ?_
      set p := ∏ t ∈ Z, (y - t) ^ n t
      have hp : p ≠ 0 := Finset.prod_ne_zero_iff.2 fun t ht =>
        pow_ne_zero _ (sub_ne_zero.2 (by rintro rfl; exact hy ht))
      have h3 := real_of_sym hs y
      have h4 : I ^ N * g (y * I) = (((f (y * I)).re / p : ℝ) : ℂ) := by
        rw [ofReal_div, h3, hval]
        have : ((p : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hp
        change _ = I ^ N * ((p : ℝ) : ℂ) * g (y * I) / _
        field_simp
      simp only [G]; rw [h4, ofReal_re]
    exact fun y => congrFun this y
  have hre : ∀ y : ℝ, (f (y * I)).re = (∏ t ∈ Z, (y - t) ^ n t) * G y := fun y => by
    have : f (y * I) = (((∏ t ∈ Z, (y - t) ^ n t) * G y : ℝ) : ℂ) := by
      rw [ofReal_mul, hGr, hval]; ring
    rw [this, ofReal_re]
  have hGne : ∀ y ∈ Icc y₁ y₂, G y ≠ 0 := fun y hy h0 => by
    have h3 : g (y * I) = 0 := by
      have := hGr y
      rw [h0, ofReal_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ I_ne_zero)
    have h4 : f (y * I) = 0 := by rw [hg, h3, mul_zero]
    exact hg0 _ (Finset.mem_map_of_mem e (hZ y hy h4)) h3
  -- constant sign of `G`
  have hG : 0 < G y₁ * G y₂ := by
    by_contra h
    have h3 : (0 : ℝ) ∈ uIcc (G y₁) (G y₂) := by
      rw [mem_uIcc]
      rcases le_total (G y₁) 0 with h4 | h4
      · left; refine ⟨h4, ?_⟩
        by_contra h5
        exact h (mul_pos_of_neg_of_neg (lt_of_le_of_ne h4 (hGne y₁ ⟨le_rfl, h12⟩)) (not_le.1 h5))
      · right; refine ⟨?_, h4⟩
        by_contra h5
        exact h (mul_pos (lt_of_le_of_ne h4 (hGne y₁ ⟨le_rfl, h12⟩).symm) (not_le.1 h5))
    obtain ⟨y, hy, hy0⟩ := intermediate_value_uIcc hGc.continuousOn h3
    rw [uIcc_of_le h12] at hy
    exact hGne y hy hy0
  have hn0 : ∀ t, n t ≠ 0 → f (t * I) = 0 := fun t ht => by
    by_contra h3
    exact ht (by simp only [n]; rw [(hf.analyticAt _).analyticOrderAt_eq_zero.2 h3]; rfl)
  have s1 := sign_prod Z n (y := y₁) fun t _ hn h => h1 (h ▸ hn0 t hn)
  have s2 := sign_prod Z n (y := y₂) fun t _ hn h => h2 (h ▸ hn0 t hn)
  have hsum : ∑ t ∈ Z with y₁ < t, n t =
      ∑ t ∈ Z with t ∈ Ioo y₁ y₂, n t + ∑ t ∈ Z with y₂ < t, n t := by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rcases lt_trichotomy t y₂ with h | h | h
    · simp [h, not_lt.2 h.le]
    · subst h
      have : n t = 0 := by by_contra h3; exact h2 (hn0 t h3)
      simp [this]
    · simp [h, not_lt.2 h.le, h12.trans_lt h]
  rw [hsum, pow_add] at s1
  rw [hre, hre]
  set A := ∑ t ∈ Z with t ∈ Ioo y₁ y₂, n t
  set B := ∑ t ∈ Z with y₂ < t, n t
  have hB : ((-1 : ℝ) ^ B) * (-1) ^ B = 1 := by rw [← mul_pow]; simp
  have h3 := mul_pos (mul_pos s1 s2) hG
  calc 0 < _ := h3
    _ = ((-1 : ℝ) ^ B * (-1) ^ B) * ((-1) ^ A *
        ((∏ t ∈ Z, (y₁ - t) ^ n t) * G y₁ * ((∏ t ∈ Z, (y₂ - t) ^ n t) * G y₂))) := by ring
    _ = _ := by rw [hB, one_mul]

end ResonanceSets
