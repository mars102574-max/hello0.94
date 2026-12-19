import Direct300.Schedule

namespace Direct300.S1490

def slice : Slice := ⟨5556542121, 5560093835, 17333605024, 17345250031, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 221983 := by decide +kernel

def plan : Schedule 5556542121 5560093835 17333605024 17345250031 :=
  .leaf slice bounds.1

end Direct300.S1490
