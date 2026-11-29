import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66714 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 13182818557 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [0, 2]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [1, 13]⟩, ⟨.or, [3, 13]⟩, ⟨.or, [3, 14]⟩, ⟨.or, [5, 12]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [15, 6]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [18, 19]⟩, ⟨.and, [16, 10]⟩, ⟨.and, [17, 11]⟩, ⟨.or, [20, 21]⟩, ⟨.or, [25, 22]⟩, ⟨.or, [26, 23]⟩, ⟨.or, [27, 24]⟩], 28⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
