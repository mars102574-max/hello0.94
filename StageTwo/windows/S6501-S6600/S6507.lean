import Direct300.Schedule

namespace Direct300.S6507

def slice : Slice := ⟨22659223141, 22662547734, 75754353116, 75765997067, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207788 := by decide +kernel

def plan : Schedule 22659223141 22662547734 75754353116 75765997067 :=
  .leaf slice bounds.1

end Direct300.S6507
