import Direct300.Schedule

namespace Direct300.S1191

def slice : Slice := ⟨4489245902, 4492830742, 13851786323, 13863418293, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 224053 := by decide +kernel

def plan : Schedule 4489245902 4492830742 13851786323 13863418293 :=
  .leaf slice bounds.1

end Direct300.S1191
