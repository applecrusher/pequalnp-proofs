import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_80050 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 2728398277 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [0, 9]⟩, ⟨.or, [12, 11]⟩, ⟨.or, [11, 10]⟩, ⟨.or, [13, 1]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [5, 16]⟩, ⟨.and, [14, 16]⟩, ⟨.or, [18, 8]⟩, ⟨.or, [19, 3]⟩, ⟨.or, [20, 6]⟩, ⟨.and, [15, 21]⟩, ⟨.and, [17, 7]⟩, ⟨.or, [22, 23]⟩], 24⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
