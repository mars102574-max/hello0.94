import Direct300.Schedule

namespace Direct300.S1028

def slice : Slice := ⟨3902940067, 3906549675, 11955775275, 11967407247, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 225601 := by decide +kernel

def plan : Schedule 3902940067 3906549675 11955775275 11967407247 :=
  .leaf slice bounds.1

end Direct300.S1028
