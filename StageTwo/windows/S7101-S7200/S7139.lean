import Direct300.Schedule

namespace Direct300.S7139

def slice : Slice := ⟨24756094121, 24759405398, 83113329142, 83124973093, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206955 := by decide +kernel

def plan : Schedule 24756094121 24759405398 83113329142 83124973093 :=
  .leaf slice bounds.1

end Direct300.S7139
