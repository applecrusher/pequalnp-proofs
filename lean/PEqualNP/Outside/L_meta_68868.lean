import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_68868 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 34558563018 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [6, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [7, 12]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [13, 16]⟩, ⟨.and, [15, 0]⟩, ⟨.and, [17, 14]⟩, ⟨.and, [18, 2]⟩, ⟨.and, [19, 3]⟩, ⟨.and, [11, 5]⟩, ⟨.or, [20, 21]⟩, ⟨.or, [25, 22]⟩, ⟨.or, [26, 23]⟩, ⟨.or, [27, 24]⟩], 28⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
