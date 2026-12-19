import Direct300.Schedule

namespace Direct300.S1233

def slice : Slice := ⟨4639846305, 4643429367, 14340837599, 14352482610, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 223942 := by decide +kernel

def plan : Schedule 4639846305 4643429367 14340837599 14352482610 :=
  .leaf slice bounds.1

end Direct300.S1233
