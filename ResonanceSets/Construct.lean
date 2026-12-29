module

public import ResonanceSets.Scale
public import ResonanceSets.AddEigen

/-!
# Scattering data with prescribed zeros
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open Filter Topology Complex Set

namespace ResonanceSets

/-- The order of a product of distinct linear factors. -/
theorem order_prod_sub {ι : Type*} [DecidableEq ι] (K : Finset ι) {p : ι → ℂ}
    (hp : Function.Injective p) (z : ℂ) :
    ((∀ i ∈ K, z ≠ p i) → analyticOrderAt (fun k => ∏ i ∈ K, (k - p i)) z = 0) ∧
    ((∃ i ∈ K, z = p i) → analyticOrderAt (fun k => ∏ i ∈ K, (k - p i)) z = 1) := by
  have hd : ∀ s : Finset ι, Differentiable ℂ fun k => ∏ i ∈ s, (k - p i) := fun s =>
    Differentiable.fun_finsetProd fun i _ => by fun_prop
  constructor
  · intro h
    rw [((hd K).analyticAt z).analyticOrderAt_eq_zero]
    exact Finset.prod_ne_zero_iff.2 fun i hi => sub_ne_zero.2 (h i hi)
  · rintro ⟨i, hi, rfl⟩
    have := ((hd K).analyticAt (p i)).analyticOrderAt_eq_natCast (n := 1)
    rw [Nat.cast_one] at this
    rw [this]
    refine ⟨fun k => ∏ j ∈ K.erase i, (k - p j), (hd _).analyticAt _, ?_, ?_⟩
    · exact Finset.prod_ne_zero_iff.2 fun j hj =>
        sub_ne_zero.2 fun h => (Finset.ne_of_mem_erase hj) (hp h).symm
    · exact Eventually.of_forall fun k => by
        rw [pow_one, smul_eq_mul, Finset.mul_prod_erase K (fun j => k - p j) hi]

/-- The multiset `S ⊔ {-iκ : κ ∈ K}`. -/
def addLow (S : ℂ → ℕ) (K : Finset ℝ) (z : ℂ) : ℕ :=
  S z + if z.re = 0 ∧ -z.im ∈ K then 1 else 0

variable {S : ℂ → ℕ} {K : Finset ℝ}

theorem addLow_low (hS : InLowerHalfPlane S) (hpos : ∀ κ ∈ K, 0 < κ) :
    InLowerHalfPlane (addLow S K) := fun z hz => by
  by_cases h : z.re = 0 ∧ -z.im ∈ K
  · linarith [hpos _ h.2]
  · exact hS z (by simpa [addLow, h] using hz)

theorem addLow_finite : {z : ℂ | z.re = 0 ∧ -z.im ∈ K}.Finite := by
  refine (K.finite_toSet.image fun κ : ℝ => -((κ : ℂ) * I)).subset fun z hz => ?_
  exact ⟨-z.im, hz.2, by apply Complex.ext <;> simp [hz.1]⟩

theorem addLow_adm (hA : Admissible S) : Admissible (addLow S K) := by
  refine ⟨fun z => by simp [addLow, hA.1], fun N => ?_⟩
  refine ((hA.2 N).union (addLow_finite (K := K))).subset fun z hz => ?_
  by_cases h : z.re = 0 ∧ -z.im ∈ K
  · exact Or.inr h
  · exact Or.inl ⟨by simpa [addLow, h] using hz.1, hz.2⟩

theorem addLow_fin (hS : {z | S z ≠ 0}.Finite) : {z | addLow S K z ≠ 0}.Finite := by
  refine (hS.union (addLow_finite (K := K))).subset fun z hz => ?_
  by_cases h : z.re = 0 ∧ -z.im ∈ K
  · exact Or.inr h
  · exact Or.inl (by simpa [addLow, h] using hz)

/-- The counting function of the parity condition. -/
theorem axisCount_eq (hS : InLowerHalfPlane S) (hpos : ∀ κ ∈ K, 0 < κ) {y : ℝ} (G : Finset ℂ)
    (hG : ∀ l, l ∈ G ↔ addLow S K l ≠ 0 ∧ l.re = 0 ∧ -y < l.im) :
    ∑ l ∈ G, addLow S K l = axisCount S K y := by
  classical
  have e : ∀ l ∈ G, l = -(((-l.im : ℝ) : ℂ) * I) := fun l hl => by
    apply Complex.ext <;> simp [((hG l).1 hl).2.1]
  have hinj : Set.InjOn (fun l : ℂ => -l.im) (G : Set ℂ) := fun l hl l' hl' h => by
    rw [e l hl, e l' hl']; simp only at h; rw [h]
  unfold addLow axisCount
  rw [Finset.sum_add_distrib, add_comm]
  congr 1
  · rw [← Finset.card_filter, ← Finset.card_image_of_injOn (f := fun l : ℂ => -l.im)
      (hinj.mono (Finset.coe_subset.2 (Finset.filter_subset _ _)))]
    congr 1; ext κ
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨l, ⟨hl, h1⟩, rfl⟩; exact ⟨h1.2, by linarith [((hG l).1 hl).2.2]⟩
    · rintro ⟨h1, h2⟩
      refine ⟨-((κ : ℂ) * I), ⟨(hG _).2 ⟨?_, by simp, by simpa using h2⟩, by simpa using h1⟩, by simp⟩
      simp [addLow, h1]
  · rw [finsum_mem_eq_sum_of_inter_support_eq (t := G.image fun l : ℂ => -l.im)]
    · rw [Finset.sum_image hinj]
      exact Finset.sum_congr rfl fun l hl => by rw [← e l hl]
    · ext β
      simp only [mem_inter_iff, mem_Ioo, Function.mem_support, Finset.coe_image, mem_image,
        SetLike.mem_coe]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨-((β : ℂ) * I), (hG _).2 ⟨by simp [addLow, h2], by simp, by simpa using h1.2⟩,
          by simp⟩, h2⟩
      · rintro ⟨⟨l, hl, rfl⟩, h2⟩
        have h3 := (hG l).1 hl
        exact ⟨⟨by linarith [addLow_low hS hpos l h3.1], by linarith [h3.2.2]⟩, h2⟩

variable {t₀ T : ℝ} {A h a ω M Q θ : ℂ → ℂ} {τ : ℂ → ℝ} {ε : ℤ}

/-- The even function with the zeros `±l`. -/
def prodP (A : ℂ → ℂ) (τ : ℂ → ℝ) (m : ℂ → ℕ) (k : ℂ) : ℂ := phi A τ m k * phi A τ m (-k)

/-- The sign of `ω(-iy) P(iy)` is given by the parity condition. -/
theorem sign_of_parity (hA : Cut t₀ T A h a) (hτ : Scale (addLow S K) τ)
    (hS : InLowerHalfPlane S) (hpos : ∀ κ ∈ K, 0 < κ)
    (hωs : ∀ y : ℝ, 0 < y → 0 < (ε : ℝ) * (ω (-(y * I))).re) {y : ℝ} (hy : 0 < y) (hyK : y ∉ K)
    (h0 : S (-(y * I)) = 0) (hp : ε * (-1) ^ axisCount S K y = 1) :
    0 < (ω (-(y * I))).re * (prodP A τ (addLow S K) (y * I)).re := by
  classical
  have hm : addLow S K (((-y : ℝ) : ℂ) * I) = 0 := by
    have e : ((-y : ℝ) : ℂ) * I = -(y * I) := by push_cast; ring
    rw [e]; simp [addLow, h0, hyK]
  have hm' : addLow S K ((y : ℂ) * I) = 0 := by
    by_contra h; have := hτ.low _ h; simp at this; linarith
  set G : Finset ℂ := ((hτ.adm.2 y).toFinset).filter fun l => l.re = 0
  have hG : ∀ l, l ∈ G ↔ addLow S K l ≠ 0 ∧ l.re = 0 ∧ -y < l.im := fun l => by
    simp only [G, Finset.mem_filter, Finite.mem_toFinset, mem_ofPred]; tauto
  have h1 := phi_axis hA hτ hm G hG
  have h2 := phi_axis hA hτ hm' ∅ (fun l => by
    simp only [Finset.notMem_empty, false_iff, not_and, not_lt]
    intro h3 _; linarith [hτ.low l h3])
  rw [Finset.sum_empty, pow_zero, one_mul] at h2
  rw [axisCount_eq hS hpos G hG] at h1
  have e : (prodP A τ (addLow S K) (y * I)).re = (phi A τ (addLow S K) (y * I)).re *
      (phi A τ (addLow S K) (((-y : ℝ) : ℂ) * I)).re := by
    rw [← mul_re_of_sym (phi_conj hA hτ) (phi_conj hA hτ)]
    unfold prodP; congr 3; push_cast; ring
  have h3 := hωs y hy
  have h4 : (ε : ℝ) * (-1) ^ axisCount S K y = 1 := by exact_mod_cast hp
  rw [e]
  set N := axisCount S K y
  set x := (ω (-(y * I))).re
  set p := (phi A τ (addLow S K) (y * I)).re
  set q := (phi A τ (addLow S K) (((-y : ℝ) : ℂ) * I)).re
  calc 0 < (ε * x) * (p * ((-1) ^ N * q)) := by positivity
    _ = (ε * (-1) ^ N) * (x * (p * q)) := by ring
    _ = _ := by rw [h4, one_mul]

/-- The parity condition gives a point in every gap where the sign is right. -/
theorem exists_gap_point (hA : Cut t₀ T A h a) (hτ : Scale (addLow S K) τ)
    (hS : InLowerHalfPlane S) (hpos : ∀ κ ∈ K, 0 < κ) (hω : Differentiable ℂ ω)
    (hωs : ∀ y : ℝ, 0 < y → 0 < (ε : ℝ) * (ω (-(y * I))).re) (hp : ParityCondition S K ε)
    {t : ℝ} (ht : t ∈ K) (hex : ∃ κ ∈ K, t < κ) :
    ∃ y : ℝ, t < y ∧ (∀ κ ∈ K, t < κ → y < κ) ∧ y ≠ 1 ∧
      0 < (ω (-(y * I))).re * (prodP A τ (addLow S K) (y * I)).re := by
  classical
  set K' := K.filter fun κ => t < κ
  have hne : K'.Nonempty := by
    obtain ⟨κ, h1, h2⟩ := hex; exact ⟨κ, Finset.mem_filter.2 ⟨h1, h2⟩⟩
  set κ₀ := K'.min' hne
  have h0 := Finset.mem_filter.1 (K'.min'_mem hne)
  have hmin : ∀ κ ∈ K, t < κ → κ₀ ≤ κ := fun κ h1 h2 => K'.min'_le κ (Finset.mem_filter.2 ⟨h1, h2⟩)
  obtain ⟨y, h1, h2, h3, h4⟩ := hp t ht κ₀ h0.1 h0.2 fun s hs hs' =>
    absurd (hmin s hs hs'.1) (not_le.2 hs'.2)
  have hy : 0 < y := (hpos t ht).trans h1
  have h5 := sign_of_parity hA hτ hS hpos hωs hy
    (fun hyK => absurd (hmin y hyK h1) (not_le.2 h2)) h3 h4
  have hd := differentiable_phi hA hτ
  have hopen : IsOpen {y : ℝ | y ∈ Ioo t κ₀ ∧
      0 < (ω (-(y * I))).re * (prodP A τ (addLow S K) (y * I)).re} := by
    have h6 := hω.continuous; have h7 := hd.continuous
    have h8 : Continuous fun y : ℝ =>
        (ω (-(y * I))).re * (prodP A τ (addLow S K) (y * I)).re := by unfold prodP; fun_prop
    exact isOpen_Ioo.inter (isOpen_lt continuous_const h8)
  obtain ⟨y', hy', h8⟩ := (dense_compl_singleton (1 : ℝ)).exists_mem_open hopen ⟨y, ⟨h1, h2⟩, h5⟩
  exact ⟨y', h8.1.1, fun κ hκ hκ' => h8.1.2.trans_le (hmin κ hκ hκ'), hy', h8.2⟩

end ResonanceSets
