import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_68026 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 60678699413 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [7, 8]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [8, 14]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [9, 13]⟩, ⟨.or, [11, 16]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [15, 0]⟩, ⟨.and, [13, 1]⟩, ⟨.and, [19, 2]⟩, ⟨.and, [17, 3]⟩, ⟨.and, [11, 4]⟩, ⟨.and, [18, 5]⟩, ⟨.or, [20, 21]⟩, ⟨.or, [26, 22]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [28, 24]⟩, ⟨.or, [29, 25]⟩], 30⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
