import Direct300.Schedule

namespace Direct300.S4209

def slice : Slice := ⟨14951453182, 14954842098, 48996385658, 49008030667, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 211808 := by decide +kernel

def plan : Schedule 14951453182 14954842098 48996385658 49008030667 :=
  .leaf slice bounds.1

end Direct300.S4209
