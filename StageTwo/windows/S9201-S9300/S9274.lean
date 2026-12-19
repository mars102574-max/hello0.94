import Direct300.Schedule

namespace Direct300.S9274

def slice : Slice := ⟨31784291003, 31787565248, 107973161124, 107984805071, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 204641 := by decide +kernel

def plan : Schedule 31784291003 31787565248 107973161124 107984805071 :=
  .leaf slice bounds.1

end Direct300.S9274
