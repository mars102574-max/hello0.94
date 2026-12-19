import Direct300.Schedule

namespace Direct300.S5701

def slice : Slice := ⟨19972047046, 19975390818, 66369329897, 66380973846, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208986 := by decide +kernel

def plan : Schedule 19972047046 19975390818 66369329897 66380973846 :=
  .leaf slice bounds.1

end Direct300.S5701
