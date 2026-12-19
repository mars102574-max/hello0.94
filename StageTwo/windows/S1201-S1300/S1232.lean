import Direct300.Schedule

namespace Direct300.S1232

def slice : Slice := ⟨4636263108, 4639846305, 14329192590, 14340837599, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 223950 := by decide +kernel

def plan : Schedule 4636263108 4639846305 14329192590 14340837599 :=
  .leaf slice bounds.1

end Direct300.S1232
