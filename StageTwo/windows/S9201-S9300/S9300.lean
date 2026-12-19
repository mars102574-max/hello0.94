import Direct300.Schedule

namespace Direct300.S9300

def slice : Slice := ⟨31869416485, 31872690338, 108275903808, 108287547755, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 204616 := by decide +kernel

def plan : Schedule 31869416485 31872690338 108275903808 108287547755 :=
  .leaf slice bounds.1

end Direct300.S9300
