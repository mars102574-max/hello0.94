import Direct300.Schedule

namespace Direct300.S2361

def slice : Slice := ⟨8615204184, 8618681884, 27476408237, 27488053245, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 217357 := by decide +kernel

def plan : Schedule 8615204184 8618681884 27476408237 27488053245 :=
  .leaf slice bounds.1

end Direct300.S2361
