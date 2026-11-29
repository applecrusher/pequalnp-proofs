import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_68680 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 37544933954 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [1, 4]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [5, 13]⟩, ⟨.or, [0, 14]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [16, 6]⟩, ⟨.and, [15, 7]⟩, ⟨.and, [17, 18]⟩, ⟨.and, [12, 9]⟩, ⟨.and, [19, 11]⟩, ⟨.or, [20, 21]⟩, ⟨.or, [25, 22]⟩, ⟨.or, [26, 23]⟩, ⟨.or, [27, 24]⟩], 28⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
