import Mathlib

open Finset

section Counting

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma card_filter_inter_eq (V : Finset α) {K k : ℕ} (hk : k ≤ K) :
    ((univ.powersetCard K).filter (fun T => (T ∩ V).card = k)).card
      = V.card.choose k * Vᶜ.card.choose (K - k) := by
  rw [← card_powersetCard k V, ← card_powersetCard (K - k) Vᶜ, ← card_product]
  refine card_bij' (fun T _ => (T ∩ V, T \ V)) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · intro T hT
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at hT
    simp only [mem_product, mem_powersetCard]
    refine ⟨⟨inter_subset_right, hT.2⟩, ⟨?_, ?_⟩⟩
    · intro a ha
      simp only [mem_sdiff] at ha
      simpa using ha.2
    · have := card_sdiff_add_card_inter T V
      omega
  · intro p hp
    simp only [mem_product, mem_powersetCard] at hp
    obtain ⟨⟨h1, h1c⟩, ⟨h2, h2c⟩⟩ := hp
    have key : ∀ a, a ∈ p.2 → a ∉ V := fun a ha => by
      have := h2 ha
      simpa using this
    have hd : Disjoint p.1 p.2 := by
      rw [disjoint_left]
      intro a ha1 ha2
      exact key a ha2 (h1 ha1)
    have hi : (p.1 ∪ p.2) ∩ V = p.1 := by
      ext a
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨h | h, hV⟩
        · exact h
        · exact absurd hV (key a h)
      · intro h
        exact ⟨Or.inl h, h1 h⟩
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
    refine ⟨?_, ?_⟩
    · rw [card_union_of_disjoint hd, h1c, h2c]
      omega
    · rw [hi, h1c]
  · intro T _
    ext a
    simp only [mem_union, mem_inter, mem_sdiff]
    tauto
  · intro p hp
    simp only [mem_product, mem_powersetCard] at hp
    obtain ⟨⟨h1, -⟩, ⟨h2, -⟩⟩ := hp
    have key : ∀ a, a ∈ p.2 → a ∉ V := fun a ha => by
      have := h2 ha
      simpa using this
    refine Prod.ext ?_ ?_
    · ext a
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨h | h, hV⟩
        · exact h
        · exact absurd hV (key a h)
      · intro h
        exact ⟨Or.inl h, h1 h⟩
    · ext a
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨h | h, hV⟩
        · exact absurd (h1 h) hV
        · exact h
      · intro h
        exact ⟨Or.inr h, key a h⟩

lemma card_filter_inter_le (V : Finset α) {K x : ℕ} (hx : x ≤ K) :
    ((univ.powersetCard K).filter (fun T => (T ∩ V).card ≤ x)).card
      = ∑ k ∈ range (x + 1), V.card.choose k * Vᶜ.card.choose (K - k) := by
  rw [card_eq_sum_card_fiberwise (f := fun T => (T ∩ V).card) (t := range (x + 1))]
  · refine sum_congr rfl fun k hk => ?_
    have hk' : k ≤ x := by
      have := mem_range.mp hk
      omega
    rw [← card_filter_inter_eq V (hk'.trans hx)]
    congr 1
    ext T
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, h2.le.trans hk'⟩, h2⟩
  · intro T hT
    have hT' : (T ∩ V).card ≤ x := (mem_filter.mp (mem_coe.mp hT)).2
    exact mem_coe.mpr (mem_range.mpr (Nat.lt_succ_of_le hT'))

end Counting

lemma tail_bound :
    (∑ k ∈ range 34, Nat.choose 200745 k * Nat.choose 201229 (148 - k)) * 10 ^ 11
      ≤ Nat.choose 401974 148 := by
  simp only [Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

structure World (Slot : Type) [Fintype Slot] [DecidableEq Slot] where
  vaccine : Finset Slot
  casesVaccine : ℕ
  casesPlacebo : ℕ
  probUnderNull : Finset (Finset Slot) → ℚ

variable {Slot : Type} [Fintype Slot] [DecidableEq Slot]

def caseSlotSets (w : World Slot) : Finset (Finset Slot) :=
  univ.powersetCard (w.casesVaccine + w.casesPlacebo)

structure Atoms (w : World Slot) : Prop where
  obs_vaccinated : w.vaccine.card = 200745
  obs_placebo : w.vaccineᶜ.card = 201229
  obs_cases_vaccinated : w.casesVaccine = 33
  obs_cases_placebo : w.casesPlacebo = 115
  asm_case_slots_uniform : ∀ E : Finset (Finset Slot),
    w.probUnderNull E = ((E ∩ caseSlotSets w).card : ℚ) / ((caseSlotSets w).card : ℚ)

theorem pvalue (w : World Slot) (h : Atoms w) :
    w.probUnderNull (univ.filter fun T => (T ∩ w.vaccine).card ≤ w.casesVaccine)
      ≤ 1 / 10 ^ 11 := by
  obtain ⟨o1, o2, o3, o4, a1⟩ := h
  have hK : w.casesVaccine + w.casesPlacebo = 148 := by omega
  have hN : (univ : Finset Slot).card = 401974 := by
    rw [card_univ, ← card_add_card_compl w.vaccine, o1, o2]
  have hE : (univ.filter fun T => (T ∩ w.vaccine).card ≤ w.casesVaccine) ∩ univ.powersetCard 148
      = (univ.powersetCard 148).filter (fun T => (T ∩ w.vaccine).card ≤ w.casesVaccine) := by
    ext T
    simp only [mem_inter, mem_filter, mem_univ, true_and]
    tauto
  rw [a1, caseSlotSets, hK, hE,
    card_filter_inter_le w.vaccine (K := 148) (x := w.casesVaccine) (by omega),
    card_powersetCard, hN, o1, o2, o3]
  rw [div_le_div_iff₀ (by exact_mod_cast Nat.choose_pos (by norm_num)) (by positivity), one_mul]
  have h' :
      (((∑ k ∈ range 34, Nat.choose 200745 k * Nat.choose 201229 (148 - k)) * 10 ^ 11 : ℕ) : ℚ)
        ≤ ((Nat.choose 401974 148 : ℕ) : ℚ) := Nat.cast_le.mpr tail_bound
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h'
  exact h'

#print axioms pvalue
