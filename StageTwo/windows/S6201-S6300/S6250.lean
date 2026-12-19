import Direct300.Schedule

namespace Direct300.S6250

def slice : Slice := ⟨21804057164, 21807387579, 72761858119, 72773502068, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208151 := by decide +kernel

def plan : Schedule 21804057164 21807387579 72761858119 72773502068 :=
  .leaf slice bounds.1

end Direct300.S6250
