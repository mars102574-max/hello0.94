import Direct300.Schedule

namespace Direct300.S2521

def slice : Slice := ⟨9170807763, 9174275166, 29339609743, 29351254754, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 216713 := by decide +kernel

def plan : Schedule 9170807763 9174275166 29339609743 29351254754 :=
  .leaf slice bounds.1

end Direct300.S2521
