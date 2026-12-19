import Direct300.Schedule

namespace Direct300.S2229

def slice : Slice := ⟨8155549850, 8159036635, 25939266993, 25950912000, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 217925 := by decide +kernel

def plan : Schedule 8155549850 8159036635 25939266993 25950912000 :=
  .leaf slice bounds.1

end Direct300.S2229
