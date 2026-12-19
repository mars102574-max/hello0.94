import Direct300.Schedule

namespace Direct300.S8070

def slice : Slice := ⟨27830598197, 27833892023, 93953846040, 93965489989, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205865 := by decide +kernel

def plan : Schedule 27830598197 27833892023 93953846040 93965489989 :=
  .leaf slice bounds.1

end Direct300.S8070
