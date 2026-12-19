import Direct300.Schedule

namespace Direct300.S9104

def slice : Slice := ⟨31227448399, 31230725236, 105993689724, 106005333673, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204803 := by decide +kernel

def plan : Schedule 31227448399 31230725236 105993689724 106005333673 :=
  .leaf slice bounds.1

end Direct300.S9104
