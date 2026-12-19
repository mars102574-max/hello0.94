import Direct300.Schedule

namespace Direct300.S9301

def slice : Slice := ⟨31872690338, 31875964177, 108287547755, 108299191706, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204615 := by decide +kernel

def plan : Schedule 31872690338 31875964177 108287547755 108299191706 :=
  .leaf slice bounds.1

end Direct300.S9301
