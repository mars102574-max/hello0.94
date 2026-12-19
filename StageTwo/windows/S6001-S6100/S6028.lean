import Direct300.Schedule

namespace Direct300.S6028

def slice : Slice := ⟨21064124395, 21067460052, 70176901351, 70188545301, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208479 := by decide +kernel

def plan : Schedule 21064124395 21067460052 70176901351 70188545301 :=
  .leaf slice bounds.1

end Direct300.S6028
