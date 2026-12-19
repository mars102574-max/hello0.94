import Direct300.Schedule

namespace Direct300.S9048

def slice : Slice := ⟨31043920872, 31047198575, 105341628558, 105353272508, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204857 := by decide +kernel

def plan : Schedule 31043920872 31047198575 105341628558 105353272508 :=
  .leaf slice bounds.1

end Direct300.S9048
