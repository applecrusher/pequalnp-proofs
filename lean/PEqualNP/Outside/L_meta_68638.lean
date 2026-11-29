import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_68638 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 65852122183 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [4, 5]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [1, 12]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [2, 14]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [20, 6]⟩, ⟨.and, [15, 7]⟩, ⟨.and, [19, 8]⟩, ⟨.and, [16, 18]⟩, ⟨.and, [17, 10]⟩, ⟨.or, [21, 22]⟩, ⟨.or, [26, 23]⟩, ⟨.or, [27, 24]⟩, ⟨.or, [28, 25]⟩], 29⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
