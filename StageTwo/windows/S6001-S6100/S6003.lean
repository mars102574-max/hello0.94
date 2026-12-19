import Direct300.Schedule

namespace Direct300.S6003

def slice : Slice := ⟨20980725137, 20984061397, 69885802618, 69897446567, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208517 := by decide +kernel

def plan : Schedule 20980725137 20984061397 69885802618 69897446567 :=
  .leaf slice bounds.1

end Direct300.S6003
