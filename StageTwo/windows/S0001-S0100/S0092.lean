import Direct300.Schedule

namespace Direct300.S0092

def slice : Slice := ⟨391985156, 395993708, 1057377781, 1068832060, 11454279⟩

theorem bounds : slice.Valid ∧ slice.pages = 250535 := by decide +kernel

def plan : Schedule 391985156 395993708 1057377781 1068832060 :=
  .leaf slice bounds.1

end Direct300.S0092
