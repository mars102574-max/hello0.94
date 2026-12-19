import Direct300.Schedule

namespace Direct300.S7266

def slice : Slice := ⟨25176466894, 25179775649, 84592110717, 84603754665, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206798 := by decide +kernel

def plan : Schedule 25176466894 25179775649 84592110717 84603754665 :=
  .leaf slice bounds.1

end Direct300.S7266
