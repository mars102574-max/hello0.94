import Direct300.Schedule

namespace Direct300.S8552

def slice : Slice := ⟨29416230452, 29419516082, 99566229650, 99577873601, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205352 := by decide +kernel

def plan : Schedule 29416230452 29419516082 99566229650 99577873601 :=
  .leaf slice bounds.1

end Direct300.S8552
