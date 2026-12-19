import Direct300.Schedule

namespace Direct300.S9164

def slice : Slice := ⟨31424031447, 31427307364, 106692326688, 106703970638, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204745 := by decide +kernel

def plan : Schedule 31424031447 31427307364 106692326688 106703970638 :=
  .leaf slice bounds.1

end Direct300.S9164
