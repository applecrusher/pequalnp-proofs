import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_68024 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 26 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 29500087235 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [6, 7]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [10, 14]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [17, 19]⟩, ⟨.and, [12, 0]⟩, ⟨.and, [23, 1]⟩, ⟨.and, [21, 2]⟩, ⟨.and, [18, 3]⟩, ⟨.and, [22, 4]⟩, ⟨.and, [20, 5]⟩, ⟨.or, [24, 25]⟩, ⟨.or, [30, 26]⟩, ⟨.or, [31, 27]⟩, ⟨.or, [32, 28]⟩, ⟨.or, [33, 29]⟩], 34⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
