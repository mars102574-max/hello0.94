import Direct300.Schedule

namespace Direct300.S1127

def slice : Slice := ⟨4259518309, 4263112405, 13107340269, 13118972240, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 224631 := by decide +kernel

def plan : Schedule 4259518309 4263112405 13107340269 13118972240 :=
  .leaf slice bounds.1

end Direct300.S1127
