import Mathlib

def Tree4 (n : ℕ) : Type :=
  {G : SimpleGraph (Fin n) // G.IsTree ∧ ∀ v, (G.neighborSet v).ncard ≤ 4}

instance tree4Setoid (n : ℕ) : Setoid (Tree4 n) where
  r G H := Nonempty (G.1 ≃g H.1)
  iseqv := ⟨fun _ => ⟨SimpleGraph.Iso.refl⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

noncomputable def trees4 (n : ℕ) : ℕ := Nat.card (Quotient (tree4Setoid n))

structure World where
  isomers : ℕ → ℕ
  programOutput : ℕ → ℕ

structure Atoms (w : World) : Prop where
  cmp_output_20 : w.programOutput 20 = 366319
  asm_program_counts_trees : ∀ n, w.programOutput n = trees4 n
  asm_alkane_is_tree : ∀ n, 1 ≤ n → w.isomers n = trees4 n

theorem isomers_C20 (w : World) (h : Atoms w) : w.isomers 20 = 366319 := by
  rw [h.asm_alkane_is_tree 20 (by norm_num), ← h.asm_program_counts_trees 20, h.cmp_output_20]

#print axioms isomers_C20
