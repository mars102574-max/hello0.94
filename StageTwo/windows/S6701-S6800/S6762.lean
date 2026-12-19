import Direct300.Schedule

namespace Direct300.S6762

def slice : Slice := ⟨23506286525, 23509605583, 78723560216, 78735204166, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207442 := by decide +kernel

def plan : Schedule 23506286525 23509605583 78723560216 78735204166 :=
  .leaf slice bounds.1

end Direct300.S6762
