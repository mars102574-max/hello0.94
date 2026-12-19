import Direct300.Schedule

namespace Direct300.S5068

def slice : Slice := ⟨17850086145, 17853447170, 58998709924, 59010353872, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210065 := by decide +kernel

def plan : Schedule 17850086145 17853447170 58998709924 59010353872 :=
  .leaf slice bounds.1

end Direct300.S5068
