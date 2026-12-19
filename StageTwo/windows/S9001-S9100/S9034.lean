import Direct300.Schedule

namespace Direct300.S9034

def slice : Slice := ⟨30998031406, 31001309326, 105178613267, 105190257216, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204870 := by decide +kernel

def plan : Schedule 30998031406 31001309326 105178613267 105190257216 :=
  .leaf slice bounds.1

end Direct300.S9034
