import Direct300.Schedule

namespace Direct300.S4980

def slice : Slice := ⟨17554201340, 17557564948, 57974042377, 57985686326, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210226 := by decide +kernel

def plan : Schedule 17554201340 17557564948 57974042377 57985686326 :=
  .leaf slice bounds.1

end Direct300.S4980
