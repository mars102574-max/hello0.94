import Direct300.Schedule

namespace Direct300.S8935

def slice : Slice := ⟨30673440157, 30676719624, 104025862275, 104037506225, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204967 := by decide +kernel

def plan : Schedule 30673440157 30676719624 104025862275 104037506225 :=
  .leaf slice bounds.1

end Direct300.S8935
