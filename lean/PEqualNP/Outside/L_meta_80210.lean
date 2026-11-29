import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_80210 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 5057401621 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [6, 3]⟩, ⟨.and, [12, 2]⟩, ⟨.or, [13, 10]⟩, ⟨.or, [12, 2]⟩, ⟨.or, [15, 11]⟩, ⟨.or, [15, 1]⟩, ⟨.or, [14, 4]⟩, ⟨.and, [18, 16]⟩, ⟨.or, [19, 8]⟩, ⟨.or, [18, 17]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [21, 22]⟩, ⟨.or, [20, 23]⟩], 24⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
