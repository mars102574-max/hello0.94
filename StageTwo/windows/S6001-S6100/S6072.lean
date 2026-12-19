import Direct300.Schedule

namespace Direct300.S6072

def slice : Slice := ⟨21210870573, 21214205174, 70689235125, 70700879074, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208413 := by decide +kernel

def plan : Schedule 21210870573 21214205174 70689235125 70700879074 :=
  .leaf slice bounds.1

end Direct300.S6072
