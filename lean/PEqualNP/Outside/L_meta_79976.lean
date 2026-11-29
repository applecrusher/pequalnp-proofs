import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_79976 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 39206523199 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [10, 11]⟩, ⟨.or, [11, 2]⟩, ⟨.or, [12, 1]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [9, 14]⟩, ⟨.or, [4, 15]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [18, 5]⟩, ⟨.or, [15, 13]⟩, ⟨.or, [6, 19]⟩, ⟨.and, [20, 21]⟩, ⟨.or, [0, 22]⟩], 23⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
