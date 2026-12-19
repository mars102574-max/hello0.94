import Direct300.Schedule

namespace Direct300.S7041

def slice : Slice := ⟨24431491288, 24434804544, 81972222101, 81983866051, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207079 := by decide +kernel

def plan : Schedule 24431491288 24434804544 81972222101 81983866051 :=
  .leaf slice bounds.1

end Direct300.S7041
