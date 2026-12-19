import Direct300.Schedule

namespace Direct300.S6777

def slice : Slice := ⟨23556070165, 23559388905, 78898219456, 78909863406, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207422 := by decide +kernel

def plan : Schedule 23556070165 23559388905 78898219456 78909863406 :=
  .leaf slice bounds.1

end Direct300.S6777
