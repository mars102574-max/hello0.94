import Direct300.Schedule

namespace Direct300.S4742

def slice : Slice := ⟨16752804968, 16756175817, 55202782418, 55214426368, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210679 := by decide +kernel

def plan : Schedule 16752804968 16756175817 55202782418 55214426368 :=
  .leaf slice bounds.1

end Direct300.S4742
