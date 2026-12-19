import Direct300.Schedule

namespace Direct300.S7042

def slice : Slice := ⟨24434804544, 24438117779, 81983866051, 81995509999, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207078 := by decide +kernel

def plan : Schedule 24434804544 24438117779 81983866051 81995509999 :=
  .leaf slice bounds.1

end Direct300.S7042
