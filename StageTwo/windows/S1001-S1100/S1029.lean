import Direct300.Schedule

namespace Direct300.S1029

def slice : Slice := ⟨3906549675, 3910159117, 11967407247, 11979039214, 11631967⟩

theorem bounds : slice.Valid ∧ slice.pages = 225591 := by decide +kernel

def plan : Schedule 3906549675 3910159117 11967407247 11979039214 :=
  .leaf slice bounds.1

end Direct300.S1029
