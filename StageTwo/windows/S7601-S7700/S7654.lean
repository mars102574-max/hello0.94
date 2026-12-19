import Direct300.Schedule

namespace Direct300.S7654

def slice : Slice := ⟨26458815219, 26462116557, 89109963086, 89121607034, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206334 := by decide +kernel

def plan : Schedule 26458815219 26462116557 89109963086 89121607034 :=
  .leaf slice bounds.1

end Direct300.S7654
