import Direct300.Schedule

namespace Direct300.S8934

def slice : Slice := ⟨30670160675, 30673440157, 104014218326, 104025862275, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204968 := by decide +kernel

def plan : Schedule 30670160675 30673440157 104014218326 104025862275 :=
  .leaf slice bounds.1

end Direct300.S8934
