import Direct300.Schedule

namespace Direct300.S1282

def slice : Slice := ⟨4815259272, 4818835837, 14911443062, 14923088073, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 223536 := by decide +kernel

def plan : Schedule 4815259272 4818835837 14911443062 14923088073 :=
  .leaf slice bounds.1

end Direct300.S1282
