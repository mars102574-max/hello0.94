import Direct300.Schedule

namespace Direct300.S7621

def slice : Slice := ⟨26349860612, 26353162565, 88725712756, 88737356704, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206373 := by decide +kernel

def plan : Schedule 26349860612 26353162565 88725712756 88737356704 :=
  .leaf slice bounds.1

end Direct300.S7621
