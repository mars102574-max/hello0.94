import Direct300.Schedule

namespace Direct300.S2677

def slice : Slice := ⟨9710987860, 9714445885, 31156231215, 31167876224, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216127 := by decide +kernel

def plan : Schedule 9710987860 9714445885 31156231215 31167876224 :=
  .leaf slice bounds.1

end Direct300.S2677
