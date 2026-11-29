import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_74607 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33275241 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.and, [1, 8]⟩, ⟨.or, [10, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [12, 4]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [11, 6]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [13, 5]⟩, ⟨.or, [9, 15]⟩, ⟨.and, [3, 18]⟩, ⟨.or, [19, 17]⟩, ⟨.and, [2, 16]⟩, ⟨.or, [21, 20]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [14, 23]⟩, ⟨.or, [24, 22]⟩], 25⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
