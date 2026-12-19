import Direct300.Schedule

namespace Direct300.S6001

def slice : Slice := ⟨20974052544, 20977388852, 69862514719, 69874158667, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208520 := by decide +kernel

def plan : Schedule 20974052544 20977388852 69862514719 69874158667 :=
  .leaf slice bounds.1

end Direct300.S6001
