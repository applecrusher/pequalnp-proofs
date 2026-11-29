import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66582 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 6195399266 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [6, 10]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [15, 0]⟩, ⟨.and, [18, 1]⟩, ⟨.and, [16, 2]⟩, ⟨.and, [12, 3]⟩, ⟨.and, [17, 4]⟩, ⟨.and, [13, 5]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [25, 21]⟩, ⟨.or, [26, 22]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [28, 24]⟩], 29⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
