import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_68652 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 24895186174 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [0, 3]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [4, 13]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [3, 15]⟩, ⟨.or, [5, 14]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [17, 6]⟩, ⟨.and, [20, 7]⟩, ⟨.and, [18, 8]⟩, ⟨.and, [16, 9]⟩, ⟨.and, [19, 10]⟩, ⟨.and, [14, 11]⟩, ⟨.or, [21, 22]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [28, 24]⟩, ⟨.or, [29, 25]⟩, ⟨.or, [30, 26]⟩], 31⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
