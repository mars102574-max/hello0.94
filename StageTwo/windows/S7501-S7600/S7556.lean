import Direct300.Schedule

namespace Direct300.S7556

def slice : Slice := ⟨26135193482, 26138496654, 87968856044, 87980499992, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206449 := by decide +kernel

def plan : Schedule 26135193482 26138496654 87968856044 87980499992 :=
  .leaf slice bounds.1

end Direct300.S7556
