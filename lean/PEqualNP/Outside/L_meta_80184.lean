import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_80184 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 1200486503 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.and, [3, 7]⟩, ⟨.or, [12, 0]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [14, 8]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [13, 4]⟩, ⟨.and, [15, 17]⟩, ⟨.or, [18, 6]⟩, ⟨.or, [16, 10]⟩, ⟨.or, [20, 1]⟩, ⟨.or, [21, 9]⟩, ⟨.or, [11, 2]⟩, ⟨.and, [22, 23]⟩, ⟨.or, [19, 24]⟩], 25⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
