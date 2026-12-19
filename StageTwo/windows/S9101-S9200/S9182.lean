import Direct300.Schedule

namespace Direct300.S9182

def slice : Slice := ⟨31482995609, 31486271251, 106901917777, 106913561728, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204728 := by decide +kernel

def plan : Schedule 31482995609 31486271251 106901917777 106913561728 :=
  .leaf slice bounds.1

end Direct300.S9182
