import Direct300.Schedule

namespace Direct300.S5798

def slice : Slice := ⟨20296274572, 20299615885, 67498792991, 67510436938, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 208833 := by decide +kernel

def plan : Schedule 20296274572 20299615885 67498792991 67510436938 :=
  .leaf slice bounds.1

end Direct300.S5798
