import Direct300.Schedule

namespace Direct300.S5703

def slice : Slice := ⟨19978734565, 19982078286, 66392617796, 66404261744, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208983 := by decide +kernel

def plan : Schedule 19978734565 19982078286 66392617796 66404261744 :=
  .leaf slice bounds.1

end Direct300.S5703
