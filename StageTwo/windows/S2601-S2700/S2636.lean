import Direct300.Schedule

namespace Direct300.S2636

def slice : Slice := ⟨9569158439, 9572618870, 30678785830, 30690430839, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216277 := by decide +kernel

def plan : Schedule 9569158439 9572618870 30678785830 30690430839 :=
  .leaf slice bounds.1

end Direct300.S2636
