import Direct300.Schedule

namespace Direct300.S6045

def slice : Slice := ⟨21120827289, 21124162537, 70374848491, 70386492440, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208453 := by decide +kernel

def plan : Schedule 21120827289 21124162537 70374848491 70386492440 :=
  .leaf slice bounds.1

end Direct300.S6045
