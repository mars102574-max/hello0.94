import Direct300.Schedule

namespace Direct300.S5631

def slice : Slice := ⟨19737919115, 19741264690, 65554253439, 65565897387, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209099 := by decide +kernel

def plan : Schedule 19737919115 19741264690 65554253439 65565897387 :=
  .leaf slice bounds.1

end Direct300.S5631
