import Direct300.Schedule

namespace Direct300.S8708

def slice : Slice := ⟨29928590765, 29931873849, 101382685759, 101394329707, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205193 := by decide +kernel

def plan : Schedule 29928590765 29931873849 101382685759 101394329707 :=
  .leaf slice bounds.1

end Direct300.S8708
