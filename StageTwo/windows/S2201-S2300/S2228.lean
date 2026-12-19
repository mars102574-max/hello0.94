import Direct300.Schedule

namespace Direct300.S2228

def slice : Slice := ⟨8152062993, 8155549850, 25927621980, 25939266993, 11645013⟩

theorem bounds : slice.Valid ∧ slice.pages = 217929 := by decide +kernel

def plan : Schedule 8152062993 8155549850 25927621980 25939266993 :=
  .leaf slice bounds.1

end Direct300.S2228
