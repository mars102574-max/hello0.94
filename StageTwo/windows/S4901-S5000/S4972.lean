import Direct300.Schedule

namespace Direct300.S4972

def slice : Slice := ⟨17527291408, 17530655253, 57880890780, 57892534729, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210241 := by decide +kernel

def plan : Schedule 17527291408 17530655253 57880890780 57892534729 :=
  .leaf slice bounds.1

end Direct300.S4972
