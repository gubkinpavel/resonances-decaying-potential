module

public import ResonanceSets.PreData

/-!
# Moving zeros to the opposite points
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open Filter Topology Complex Set

namespace ResonanceSets

variable {ι : Type*} [DecidableEq ι]

/-- Zeros `a t` of an entire function are moved to `-a t`. -/
theorem exists_move {f : ℂ → ℂ} (hf : Differentiable ℂ f) (T : Finset ι) (a : ι → ℂ)
    (ha : Set.InjOn a T) (h0 : ∀ t ∈ T, f (a t) = 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ k, g k * ∏ t ∈ T, (k - a t) = f k * ∏ t ∈ T, (k + a t) := by
  induction T using Finset.induction_on with
  | empty => exact ⟨f, hf, fun k => by simp⟩
  | insert t T ht ih =>
    obtain ⟨g, hg, h1⟩ := ih (ha.mono (by simp)) fun s hs => h0 s (Finset.mem_insert_of_mem hs)
    have h2 : g (a t) = 0 := by
      have h3 := h1 (a t)
      rw [h0 t (Finset.mem_insert_self _ _), zero_mul] at h3
      refine (mul_eq_zero.1 h3).resolve_right (Finset.prod_ne_zero_iff.2 fun s hs => ?_)
      rw [sub_ne_zero]
      intro h4
      exact ht (ha (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hs) h4 ▸ hs)
    have hd : Differentiable ℂ (dslope g (a t)) := by
      rw [← differentiableOn_univ, differentiableOn_dslope univ_mem]
      exact hg.differentiableOn
    refine ⟨fun k => dslope g (a t) k * (k + a t), hd.mul (by fun_prop), fun k => ?_⟩
    have h3 : dslope g (a t) k * (k - a t) = g k := by
      have := sub_smul_dslope g (a t) k
      rw [h2, sub_zero, smul_eq_mul] at this
      rw [mul_comm]; exact this
    rw [Finset.prod_insert ht, Finset.prod_insert ht]
    linear_combination (k + a t) * (∏ s ∈ T, (k - a s)) * h3 + (k + a t) * h1 k

omit [DecidableEq ι] in
/-- Cancellation of a product with finitely many zeros. -/
theorem eq_of_mul_prod {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g) (T : Finset ι)
    (a : ι → ℂ) (h : ∀ k, f k * ∏ t ∈ T, (k - a t) = g k * ∏ t ∈ T, (k - a t)) : f = g := by
  have hd : Dense (((T.image a : Finset ℂ) : Set ℂ)ᶜ) :=
    (T.image a).countable_toSet.dense_compl ℝ
  refine Continuous.ext_on hd hf hg fun k hk => ?_
  refine mul_right_cancel₀ (Finset.prod_ne_zero_iff.2 fun t ht => ?_) (h k)
  rw [sub_ne_zero]
  exact fun h1 => hk (by simpa using ⟨t, ht, h1.symm⟩)

variable {f g : ℂ → ℂ} {T : Finset ι} {a : ι → ℂ}

omit [DecidableEq ι] in
theorem prod_neg_flip (T : Finset ι) (a : ι → ℂ) (k : ℂ) :
    (∏ t ∈ T, (-k - a t)) = (-1) ^ T.card * ∏ t ∈ T, (k + a t) := by
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun t _ => by ring

omit [DecidableEq ι] in
theorem move_prod (hf : Continuous f) (hg : Continuous g)
    (h : ∀ k, g k * ∏ t ∈ T, (k - a t) = f k * ∏ t ∈ T, (k + a t)) (k : ℂ) :
    g k * g (-k) = f k * f (-k) := by
  have e : (fun k => g k * g (-k)) = fun k => f k * f (-k) := by
    refine eq_of_mul_prod (by fun_prop) (by fun_prop) (T.disjSum T) (Sum.elim a fun t => -a t)
      fun k => ?_
    simp only [Finset.prod_disjSum, Sum.elim_inl, Sum.elim_inr, sub_neg_eq_add]
    have h1 := h k
    have h2 := h (-k)
    have h3 : (∏ t ∈ T, (-k + a t)) = (-1) ^ T.card * ∏ t ∈ T, (k - a t) := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun t _ => by ring
    rw [prod_neg_flip, h3] at h2
    have h4 : ((-1 : ℂ) ^ T.card) ≠ 0 := by simp
    have h5 : g (-k) * ∏ t ∈ T, (k + a t) = f (-k) * ∏ t ∈ T, (k - a t) :=
      mul_left_cancel₀ h4 (by linear_combination h2)
    linear_combination g (-k) * (∏ t ∈ T, (k + a t)) * h1 + f k * (∏ t ∈ T, (k + a t)) * h5
  exact congrFun e k

omit [DecidableEq ι] in
theorem move_sym (hf : ∀ k, f (-conj k) = conj (f k)) (hg : Continuous g)
    (ha : ∀ t ∈ T, conj (a t) = -a t)
    (h : ∀ k, g k * ∏ t ∈ T, (k - a t) = f k * ∏ t ∈ T, (k + a t)) (k : ℂ) :
    g (-conj k) = conj (g k) := by
  have hc : ∀ s : ℂ, s = 1 ∨ s = -1 → ∀ k, conj (∏ t ∈ T, (-conj k + s * a t)) =
      (-1) ^ T.card * ∏ t ∈ T, (k + s * a t) := fun s hs k => by
    rw [map_prod, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t ht => ?_
    rcases hs with rfl | rfl <;> simp [ha t ht] <;> ring
  have e : (fun k => conj (g (-conj k))) = g := by
    refine eq_of_mul_prod (by fun_prop) hg T a fun k => ?_
    have h1 := congrArg conj (h (-conj k))
    have c1 := hc 1 (.inl rfl) k
    have c2 := hc (-1) (.inr rfl) k
    simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at c1 c2
    rw [map_mul, map_mul, c1, c2, hf, conj_conj] at h1
    have h4 : ((-1 : ℂ) ^ T.card) ≠ 0 := by simp
    rw [h k]
    exact mul_left_cancel₀ h4 (by linear_combination h1)
  have := congrFun e (-conj k)
  simp only [map_neg, conj_conj, neg_neg] at this
  exact this.symm

/-- Estimates of the quotient far from the zeros. -/
theorem move_ratio (T : Finset ι) (a : ι → ℂ) {R : ℝ} (hR : 0 < R) (hT : ∀ t ∈ T, ‖a t‖ ≤ R) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k : ℂ, 2 * R ≤ ‖k‖ → ∃ q : ℂ, ‖q‖ ≤ C ∧ ‖k‖ * ‖q - 1‖ ≤ C ∧
      ∏ t ∈ T, (k + a t) = q * ∏ t ∈ T, (k - a t) := by
  induction T using Finset.induction_on with
  | empty => exact ⟨1, le_rfl, fun k _ => ⟨1, by simp, by simp, by simp⟩⟩
  | insert t T ht ih =>
    obtain ⟨C, hC, h⟩ := ih fun s hs => hT s (Finset.mem_insert_of_mem hs)
    refine ⟨3 * C + 4 * R, by linarith, fun k hk => ?_⟩
    obtain ⟨q, h1, h2, h3⟩ := h k hk
    have ht' := hT t (Finset.mem_insert_self _ _)
    have h4 : ‖k‖ / 2 ≤ ‖k - a t‖ := by
      have := norm_sub_norm_le k (a t); linarith
    have h5 : 0 < ‖k - a t‖ := by linarith
    have h6 : k - a t ≠ 0 := norm_pos_iff.1 h5
    set x := (k + a t) / (k - a t)
    have hx : ‖k‖ * ‖x - 1‖ ≤ 4 * R := by
      have : x - 1 = 2 * a t / (k - a t) := by simp only [x]; field_simp; ring
      rw [this, norm_div, norm_mul, norm_ofNat, mul_div_assoc', div_le_iff₀ h5]
      have := norm_nonneg (a t)
      nlinarith [norm_nonneg k]
    have hx3 : ‖x‖ ≤ 3 := by
      simp only [x]
      rw [norm_div, div_le_iff₀ h5]
      have := norm_add_le k (a t); linarith
    refine ⟨q * x, ?_, ?_, ?_⟩
    · rw [norm_mul]
      calc ‖q‖ * ‖x‖ ≤ C * 3 := by gcongr
        _ ≤ _ := by linarith
    · calc ‖k‖ * ‖q * x - 1‖ = ‖k‖ * ‖(q - 1) * x + (x - 1)‖ := by ring_nf
        _ ≤ ‖k‖ * (‖q - 1‖ * ‖x‖ + ‖x - 1‖) := by
            gcongr; exact (norm_add_le _ _).trans (by rw [norm_mul])
        _ = ‖k‖ * ‖q - 1‖ * ‖x‖ + ‖k‖ * ‖x - 1‖ := by ring
        _ ≤ C * 3 + 4 * R := by gcongr
        _ = _ := by ring
    · rw [Finset.prod_insert ht, Finset.prod_insert ht, h3]
      simp only [x]; field_simp

end ResonanceSets
