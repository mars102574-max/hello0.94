import Direct300.Schedule

namespace Direct300.S7243

def slice : Slice := ⟨25100360090, 25103669298, 84324299880, 84335943830, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206826 := by decide +kernel

def plan : Schedule 25100360090 25103669298 84324299880 84335943830 :=
  .leaf slice bounds.1

end Direct300.S7243
