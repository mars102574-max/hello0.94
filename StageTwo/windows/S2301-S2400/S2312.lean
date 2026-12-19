import Direct300.Schedule

namespace Direct300.S2312

def slice : Slice := ⟨8444714515, 8448195522, 26905802773, 26917447783, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 217563 := by decide +kernel

def plan : Schedule 8444714515 8448195522 26905802773 26917447783 :=
  .leaf slice bounds.1

end Direct300.S2312
