import Direct300.Schedule

namespace Direct300.S6002

def slice : Slice := ⟨20977388852, 20980725137, 69874158667, 69885802618, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208518 := by decide +kernel

def plan : Schedule 20977388852 20980725137 69874158667 69885802618 :=
  .leaf slice bounds.1

end Direct300.S6002
