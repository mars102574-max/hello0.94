import Direct300.Schedule

namespace Direct300.S8071

def slice : Slice := ⟨27833892023, 27837185831, 93965489989, 93977133937, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205863 := by decide +kernel

def plan : Schedule 27833892023 27837185831 93965489989 93977133937 :=
  .leaf slice bounds.1

end Direct300.S8071
