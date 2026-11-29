import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_68770 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 32388942382 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [7, 9]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [10, 13]⟩, ⟨.or, [11, 13]⟩, ⟨.and, [17, 0]⟩, ⟨.and, [15, 1]⟩, ⟨.and, [14, 3]⟩, ⟨.and, [12, 4]⟩, ⟨.and, [16, 5]⟩, ⟨.or, [18, 19]⟩, ⟨.or, [23, 20]⟩, ⟨.or, [24, 21]⟩, ⟨.or, [25, 22]⟩], 26⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
