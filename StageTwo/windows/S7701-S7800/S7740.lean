import Direct300.Schedule

namespace Direct300.S7740

def slice : Slice := ⟨26742662653, 26745962402, 90111342736, 90122986683, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206235 := by decide +kernel

def plan : Schedule 26742662653 26745962402 90111342736 90122986683 :=
  .leaf slice bounds.1

end Direct300.S7740
