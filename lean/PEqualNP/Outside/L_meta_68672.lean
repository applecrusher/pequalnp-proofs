import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_68672 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 45946689068 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [9, 11]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [6, 13]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [7, 12]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [11, 15]⟩, ⟨.and, [13, 0]⟩, ⟨.and, [17, 1]⟩, ⟨.and, [14, 2]⟩, ⟨.and, [12, 3]⟩, ⟨.and, [18, 4]⟩, ⟨.and, [16, 5]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [25, 21]⟩, ⟨.or, [26, 22]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [28, 24]⟩], 29⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
