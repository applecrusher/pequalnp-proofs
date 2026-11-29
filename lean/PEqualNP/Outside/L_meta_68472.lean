import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_68472 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 57183435420 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [6, 10]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [10, 15]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [17, 0]⟩, ⟨.and, [18, 1]⟩, ⟨.and, [20, 2]⟩, ⟨.and, [16, 3]⟩, ⟨.and, [10, 4]⟩, ⟨.and, [19, 5]⟩, ⟨.or, [21, 22]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [28, 24]⟩, ⟨.or, [29, 25]⟩, ⟨.or, [30, 26]⟩], 31⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
