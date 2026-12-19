import Direct300.Schedule

namespace Direct300.S2679

def slice : Slice := ⟨9717903852, 9721361761, 31179521232, 31191166242, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 216120 := by decide +kernel

def plan : Schedule 9717903852 9721361761 31179521232 31191166242 :=
  .leaf slice bounds.1

end Direct300.S2679
