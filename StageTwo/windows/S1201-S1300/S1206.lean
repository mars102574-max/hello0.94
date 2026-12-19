import Direct300.Schedule

namespace Direct300.S1206

def slice : Slice := ⟨4543052022, 4546638785, 14026422345, 14038067354, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 224173 := by decide +kernel

def plan : Schedule 4543052022 4546638785 14026422345 14038067354 :=
  .leaf slice bounds.1

end Direct300.S1206
