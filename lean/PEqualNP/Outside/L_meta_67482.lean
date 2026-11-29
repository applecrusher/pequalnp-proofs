import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_67482 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 20201761796 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [1, 4]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [5, 12]⟩, ⟨.or, [5, 13]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [17, 7]⟩, ⟨.and, [18, 8]⟩, ⟨.and, [16, 10]⟩, ⟨.and, [15, 11]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [24, 21]⟩, ⟨.or, [25, 22]⟩, ⟨.or, [26, 23]⟩], 27⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
