import Direct300.Schedule

namespace Direct300.S7853

def slice : Slice := ⟨27115418758, 27118716449, 91427109016, 91438752966, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206106 := by decide +kernel

def plan : Schedule 27115418758 27118716449 91427109016 91438752966 :=
  .leaf slice bounds.1

end Direct300.S7853
