import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_73753 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24624488 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [0, 9]⟩, ⟨.or, [10, 1]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [11, 2]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [13, 3]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [7, 16]⟩, ⟨.and, [12, 16]⟩, ⟨.or, [18, 4]⟩, ⟨.or, [19, 8]⟩, ⟨.or, [14, 3]⟩, ⟨.and, [20, 15]⟩, ⟨.and, [17, 21]⟩, ⟨.or, [22, 23]⟩], 24⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
