import Direct300.Schedule

namespace Direct300.S8553

def slice : Slice := ⟨29419516082, 29422801696, 99577873601, 99589517552, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205351 := by decide +kernel

def plan : Schedule 29419516082 29422801696 99577873601 99589517552 :=
  .leaf slice bounds.1

end Direct300.S8553
