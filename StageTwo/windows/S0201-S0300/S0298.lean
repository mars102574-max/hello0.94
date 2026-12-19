import Direct300.Schedule

namespace Direct300.S0298

def slice : Slice := ⟨1203563844, 1207405212, 3461494603, 3473154869, 11660266⟩

theorem bounds : slice.Valid ∧ slice.pages = 240086 := by decide +kernel

def plan : Schedule 1203563844 1207405212 3461494603 3473154869 :=
  .leaf slice bounds.1

end Direct300.S0298
