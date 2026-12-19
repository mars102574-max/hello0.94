import Direct300.Schedule

namespace Direct300.S4208

def slice : Slice := ⟨14948064231, 14951453182, 48984740651, 48996385658, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 211810 := by decide +kernel

def plan : Schedule 14948064231 14951453182 48984740651 48996385658 :=
  .leaf slice bounds.1

end Direct300.S4208
