import Direct300.Schedule

namespace Direct300.S1701

def slice : Slice := ⟨6303629998, 6307160102, 19790702014, 19802347021, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 220632 := by decide +kernel

def plan : Schedule 6303629998 6307160102 19790702014 19802347021 :=
  .leaf slice bounds.1

end Direct300.S1701
