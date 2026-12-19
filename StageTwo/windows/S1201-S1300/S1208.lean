import Direct300.Schedule

namespace Direct300.S1208

def slice : Slice := ⟨4550225410, 4553811895, 14049712366, 14061357372, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 224156 := by decide +kernel

def plan : Schedule 4550225410 4553811895 14049712366 14061357372 :=
  .leaf slice bounds.1

end Direct300.S1208
