import Direct300.Schedule

namespace Direct300.S5115

def slice : Slice := ⟨18008023019, 18011382685, 59545975544, 59557619494, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209980 := by decide +kernel

def plan : Schedule 18008023019 18011382685 59545975544 59557619494 :=
  .leaf slice bounds.1

end Direct300.S5115
