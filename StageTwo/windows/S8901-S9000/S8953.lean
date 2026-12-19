import Direct300.Schedule

namespace Direct300.S8953

def slice : Slice := ⟨30732468152, 30735747336, 104235453366, 104247097315, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204949 := by decide +kernel

def plan : Schedule 30732468152 30735747336 104235453366 104247097315 :=
  .leaf slice bounds.1

end Direct300.S8953
