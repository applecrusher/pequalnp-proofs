import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66940 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 42339586837 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [6, 8]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [14, 17]⟩, ⟨.and, [18, 0]⟩, ⟨.and, [16, 1]⟩, ⟨.and, [19, 2]⟩, ⟨.and, [13, 3]⟩, ⟨.and, [21, 4]⟩, ⟨.and, [20, 5]⟩, ⟨.or, [22, 23]⟩, ⟨.or, [28, 24]⟩, ⟨.or, [29, 25]⟩, ⟨.or, [30, 26]⟩, ⟨.or, [31, 27]⟩], 32⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
