import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_68650 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 22518020475 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [0, 2]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [3, 12]⟩, ⟨.or, [0, 13]⟩, ⟨.or, [1, 14]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [4, 14]⟩, ⟨.or, [5, 13]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [12, 17]⟩, ⟨.and, [16, 6]⟩, ⟨.and, [18, 20]⟩, ⟨.and, [19, 8]⟩, ⟨.and, [21, 10]⟩, ⟨.and, [15, 11]⟩, ⟨.or, [22, 23]⟩, ⟨.or, [27, 24]⟩, ⟨.or, [28, 25]⟩, ⟨.or, [29, 26]⟩], 30⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
